# docs/summary: reports on finished rounds of work

**Every round of optimization and every experiment ends with a summary here**, also when the result is
negative or the round is cut short. Write it before reporting the round as done.

File name `yyyy-mm-dd-<slug>.md`, dated when the summary is written. A later, substantially different
account is a new file with a pointer from the old one.

A summary states:

1. the question, and the baseline (commit, build, machine class, workload, limits);
2. how to reproduce it;
3. the results, as measured, including what failed, timed out or was not measured;
4. what they do and do not show;
5. what to do next, and links to the notes (`../note/`) that came out of the round.

Raw outputs stay outside the repository (`data/`).

Earlier accounts that predate this directory and stay where they are:
[`2026-12-24-work-report.md`](../2026-12-24-work-report.md),
[`2026-12-25-profile-ore.md`](../2026-12-25-profile-ore.md),
[`2026-12-25-benchmark-survey.md`](../2026-12-25-benchmark-survey.md),
[`2026-12-25-performance-comparison.md`](../2026-12-25-performance-comparison.md).
