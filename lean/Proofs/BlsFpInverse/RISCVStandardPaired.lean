import Proofs.BlsFpInverse.RISCVStandardTail
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU Access Reg memoryEvent)
open Crypto.Poly1305.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def callEvents (base : Addr) : List (List Access) := [[.fetch (base+46#64) 4]]

def instructionBound : Nat := Crypto.BlsFpPow.RISCV64.Standard.instructionBound + 37

inductive Native {base : Addr} (c : Invocation base) : List (List Access) → CPU → Prop where
  | call {s : CPU} {front middle back : List (List Access)}
      (prelude : Replay preludeImage c.cpu.pc c.cpu entry front (entered c.cpu))
      (power : Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (powerEntry c.cpu) middle s)
      (powered : Powered c s) (tail : Replay tailImage s.pc s finish back (finished s)) :
      Native c (front ++ (callEvents base ++ (middle ++ back))) (finished s)

private theorem known_stack {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0#5,2#5] s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
  · exact sp

private theorem entry_public {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    observations entry c.cpu = observations entry d.cpu := by
  have checked : (publicPath entry [0#5,2#5]).isSome = true := by decide +kernel
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp checked
  exact (public_path valid (known_stack (c.pc.trans d.pc.symm) same.stack)).1

private theorem tail_public {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {s t : CPU} (left : Powered c s) (right : Powered d t) :
    observations finish s = observations finish t := by
  let before := finish.dropLast
  let ret := scalar .ret 2
  have checked : (publicPath before [0#5,2#5]).isSome = true := by decide +kernel
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp checked
  have trace := public_path valid
    (known_stack (left.pc.trans right.pc.symm) (by rw [left.stack, right.stack, same.stack]))
  have shape : finish = before ++ [ret] := by decide +kernel
  rw [shape]
  have append (q : CPU) : observations (before ++ [ret]) q =
      observations before q ++ [[.fetch (execute before q).pc 2]] := by
    induction before generalizing q with
    | nil => rfl
    | cons op ops ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]
  rw [append, append, trace.1, trace.2.pc]

theorem paired {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    ∃ outC outD events, events.length ≤ instructionBound ∧ Native c events outC ∧ Native d events outD := by
  obtain ⟨frontC, firstC⟩ := prelude_replay c
  obtain ⟨frontD, firstD⟩ := prelude_replay d
  have front_eq := firstC.observations_eq.trans ((entry_public same).trans firstD.observations_eq.symm)
  obtain ⟨_, _, middle, work, childC, childD, valueC, valueD⟩ :=
    Crypto.BlsFpPow.RISCV64.Standard.paired (child_public same)
  obtain ⟨s, pathC, resultC⟩ := restore_power_result c childC valueC
  obtain ⟨t, pathD, resultD⟩ := restore_power_result d childD valueD
  obtain ⟨backC, finishC⟩ := tail_replay resultC
  obtain ⟨backD, finishD⟩ := tail_replay resultD
  have back_eq := finishC.observations_eq.trans ((tail_public same resultC resultD).trans finishD.observations_eq.symm)
  refine ⟨finished s, finished t, frontC ++ (callEvents base ++ (middle ++ backC)), ?_,
    .call firstC pathC resultC finishC, ?_⟩
  · have sizeFront : entry.length = 20 := by decide +kernel
    have sizeBack : finish.length = 16 := by decide +kernel
    simp only [List.length_append, firstC.event_count, finishC.event_count, sizeFront, sizeBack, instructionBound]
    change 20 + (1 + (middle.length + 16)) ≤ _
    omega
  · rw [front_eq, back_eq]
    exact .call firstD pathD resultD finishD

private theorem block_platform {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events t)
    (r : Reg) (checked : (ops.all fun op => decide (op.target ≠ some r)) = true) : t.reg r = s.reg r :=
  run.keeps_register r (fun op present => of_decide_eq_true (List.all_eq_true.mp checked op present))

theorem Native.platform {base : Addr} {c : Invocation base} {events : List (List Access)} {out : CPU}
    (run : Native c events out) (r : Reg) (h : r = 3#5 ∨ r = 4#5) : out.reg r = c.cpu.reg r := by
  cases run with
  | call prelude power powered tail =>
    have pre := block_platform prelude r (by rcases h with rfl | rfl <;> decide +kernel)
    have last := block_platform tail r (by rcases h with rfl | rfl <;> decide +kernel)
    exact last.trans ((power.platform r h).trans ((power_reg _ r
      (by rcases h with rfl | rfl <;> decide)).trans pre))

end Crypto.BlsFpInverse.RISCV64.Standard
