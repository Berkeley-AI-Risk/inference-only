# Token rate of the Qwen3-32B pipeline: PENDING

**PENDING. No Qwen3-32B token rate has been measured.** `TOKEN-RATE.json` lists the four cluster jobs (one per
card, cluster job IDs 42435983 to 42435986; submitted to the cluster, queued, not yet started) that will measure it, and the method; its `measured` field is empty.

When the jobs finish, this folder gains one folder per job, `card<k>-<job>/`, holding the simulation runner's log
(`runner.log`) and the job's result lines (`RESULT-LINES.txt`), and `TOKEN-RATE.json` gains the figures:

- each card's stage clocks, counted from its STEP command (cards 0–2: until the stage has sent card OUT and
  retired; card 3: until the greedy token);
- clocks per token for one user (the sum of the four stages) and with four tapes in flight (the slowest stage),
  each also as tokens/s/MHz (one million divided by the clocks).

`check_token_rate.py` (step `token-rate` in `../../REPRODUCE-STEPS.json`) then recomputes every figure from the job
folders, checks each layer boundary against `../real-weights-sim/REFERENCE.json` and card 3's token against the
reference token (25), and compares the result with `TOKEN-RATE.json`. While the record is pending, it checks only
that no figure is given.

Each card starts from the reference output of the previous card, so the four runs time each stage separately; they
do not chain one card's simulated output into the next. Cable transit between cards is not simulated.
