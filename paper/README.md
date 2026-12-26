# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certs/check_all.py` | Replay both certificate checkers on the 18 cases r = 79..167. | Section 4 | not run for this page |
| `paper/certs/checkers/t2_cert.py` | See the comment at its top; it also names files that are not here | not named in the text | not run for this page; used by `certs/check_all.py` |
| `paper/certs/checkers/t2_cert2.py` | See the comment at its top; it also names files that are not here | not named in the text | not run for this page; used by `certs/check_all.py` |
| `paper/certs/third_check.py` | Replay a separately authored certificate checker with exact GMP operations. | not named in the text | not run for this page |
| `paper/compute.py` | Hermetic exact computation for the Draft 4 manuscript. | Section 4 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and gmpy2.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `inputs/lean-receipt-opn.json`, of which the copy here differs, see Checksums
- `compute.py` reads `references-checked.md`, not in this folder

These files belong to the edition 2026-12-12-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean-receipt-opn.json`: the record as the Lean package here holds it. SHA-256 of the original: `e222485d325f48d5336b93630ff96608d7f77ae6ce29fce9a9287e36722c1648`; of this copy: `d3ba6d526d00d96e2d3f3944b4b1902dc5ca6d44353c8fe0084279fccf7d91fe`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `8b7518ae53d139f58af07f2f4bea0a6004f2b6b8c8b77e184e172cbeec61ee8f`; of this copy: `2499f5e93727eb0a3a6807178b67c62eb1566ed710150bd948520732b7f700dd`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `6cd442848e97d29cbc4bb9c53fb49e1b226d5e24055da9b516bfa0949580a0a4`; of this copy: `0cdcea91842b2b6e641f53b5a3de2374b6fa202a4a091a342858c84b91e07410`.
