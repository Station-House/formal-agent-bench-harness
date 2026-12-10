# Contributing to FormalAgentBench

Thank you for your interest. Issues and pull requests are welcome for the grader, the trusted
checker, the escape tests and the documentation. New benchmark items go through Stationhouse's item
review (vacuity witnesses and an expert-checked answer key), so please open an issue before you
write one.

## Developer Certificate of Origin

Every commit must be signed off under the [Developer Certificate of Origin
1.1](https://developercertificate.org/): by adding a `Signed-off-by` line you certify that you
wrote the contribution, or otherwise have the right to submit it under this repository's licences.

```
git commit -s -m "Your message"
```

The sign-off must use your real name and an email address you can be reached at.

## Licences

By contributing, you agree that your contribution is licensed as the rest of the repository:

- code and Lean (`grader/`, `items/**/*.lean`, `items/**/*.toml`, CI): [Apache License
  2.0](LICENSE);
- prose (`README.md`, `CONTRIBUTING.md`, `items/**/*.md`): [Creative Commons Attribution
  4.0](LICENSE-docs).

## Before you open a pull request

Run `python3 grader/grade.py --self-test`. It must pass. If you change the grader, add an escape
test to `grader/tests/` for anything it now rejects.

## Security

If you find a way for a submission to pass without a real proof, or to read anything outside its
sandbox, please report it privately through GitHub's security advisories for this repository
rather than in a public issue.
