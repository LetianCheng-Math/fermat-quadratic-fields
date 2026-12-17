"""Optional provenance check. Reads a pinned GitHub revision and the public MIT log.
Checking a log is not a Lean build. No downloaded code is executed.
"""
from hashlib import sha256
from urllib.request import urlopen
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

revision = "d8a83e95f2784780115951f4e26343f0de305676"
base = "https://raw.githubusercontent.com/openai/math/" + revision + "/lean/OAI/NumberTheory/"
report = "https://math.mit.edu/~drew/beal/logs/replay-results.txt"
hashes = {
    "Beal/Band.lean": "758cd84cbb5ee0c9073175fd0282438e7e0c68815d6e28a70fe65c09229cf366",
    "Beal/Jets.lean": "75af588feef213de2d06bacc78b1280598e0db8e388920cc1243d74e7fa46111",
    "Beal/Spectral.lean": "a716197fa6e37d4c5ba097a38961a985402c332a27663148f52e34b0f9db741f",
    "Beal/SpectralBound/Inequality.lean": "1b61249edb4c22b53671e18d9f3c4f6a41be45abd30b55984f9c20c57824eacc",
    "Transcendence/Arith/Place/Defs.lean": "b65ad7b0d0d2e70a3ca3b509b42be906c24a6bdd585edf8fa6ae6543a3d88466",
    "Transcendence/Arith/Place/FixedEmbedding.lean": "0a6ff0c734971c1fae56411aaeb6a90189350b9392f2a74c6cafa8f708857538",
}

def download(url):
    with urlopen(url, timeout=45) as response:
        return response.read().replace(b"\r\n", b"\n")

def check_file(name):
    actual = sha256(download(base + name)).hexdigest()
    if actual != hashes[name]:
        raise ValueError("source mismatch for " + name)
    return name + "  " + actual

if __name__ == "__main__":
    print(revision)
    with ThreadPoolExecutor(6) as pool:
        for line in pool.map(check_file, hashes):
            print(line)
    ok = {s[0] for line in download(report).decode().splitlines()
          if len(s := line.split()) >= 2 and s[1] == 'ok'}
    selected = set(Path(__file__).with_name("modules.txt").read_text().splitlines())
    endpoint = "OAI.NumberTheory.Beal.SpectralBound.Inequality"
    if endpoint not in selected or selected - ok:
        raise ValueError(sorted(selected - ok))
    print(len(selected), "modules listed as ok in", report)
    print("This checks source identity and reported module names, not the new proof.")
