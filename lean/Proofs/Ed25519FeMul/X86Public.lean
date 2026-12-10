import Proofs.Ed25519FeMul.X86Frame
import Proofs.X25519Mul.X86Trace

namespace Crypto.Ed25519.FeMul.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (Replay localAccesses execute_append)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (SamePublic SpanOutside stackBase publicEvents publicEvents_append
  serial_public linear_address tickBytes pure_observe)

private theorem events_length (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp [publicEvents, ih]

private theorem old_prefix_shared {s t : Cpu} (same : SamePublic s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (leftS : SpanOutside (s.regs.get .rsi) (stackBase s))
    (rightS : SpanOutside (s.regs.get .rdx) (stackBase s))
    (leftT : SpanOutside (t.regs.get .rsi) (stackBase t))
    (rightT : SpanOutside (t.regs.get .rdx) (stackBase t)) :
    publicEvents sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] s) =
      publicEvents sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] t) := by
  have h := serial_public same liveS liveT leftS rightS leftT rightT
  have code : Crypto.X25519.Mul.X86_64.program = [Crypto.X25519.Mul.X86_64.reserve] ++
      sharedBody ++ Crypto.X25519.Mul.X86_64.exit := by rfl
  rw [code, publicEvents_append, publicEvents_append] at h
  have cut := congrArg (fun xs => (xs.drop 1).take sharedBody.length) h
  simpa [publicEvents, publicEvents_append, events_length] using cut

private theorem cancel72 (u v : BitVec 64) (h : u + 72#64 = v + 72#64) : u = v := by bv_omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem serial_public_ed {s t : Cpu} (same : SamePublic s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (leftS : SpanOutside ((execute argumentPermutation s).regs.get .rsi) (stackBase (execute argumentPermutation s)))
    (rightS : SpanOutside ((execute argumentPermutation s).regs.get .rdx) (stackBase (execute argumentPermutation s)))
    (leftT : SpanOutside ((execute argumentPermutation t).regs.get .rsi) (stackBase (execute argumentPermutation t)))
    (rightT : SpanOutside ((execute argumentPermutation t).regs.get .rdx) (stackBase (execute argumentPermutation t))) :
    publicEvents program s = publicEvents program t := by
  let a := execute argumentPermutation s
  let b := execute argumentPermutation t
  obtain ⟨ma, sa, la, da, xa, ya⟩ := permutation_facts s liveS
  obtain ⟨mb, sb, lb, db, xb, yb⟩ := permutation_facts t liveT
  have pc : a.rip = b.rip := by
    rw [linear_address s argumentPermutation (by decide +kernel) la,
      linear_address t argumentPermutation (by decide +kernel) lb, same.pc]
  have aligned : SamePublic a b := ⟨pc, sa.trans (same.stack.trans sb.symm), xa.trans (same.dest.trans xb.symm),
    ya.trans (same.left.trans yb.symm), da.trans (same.right.trans db.symm)⟩
  let q := execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] a)
  let r := execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] b)
  obtain ⟨_, qsp, qlive⟩ := before_exit a la leftS rightS
  obtain ⟨_, rsp, rlive⟩ := before_exit b lb leftT rightT
  change q.regs.get .rsp + 72#64 = a.regs.get .rsp at qsp
  change r.regs.get .rsp + 72#64 = b.regs.get .rsp at rsp
  have qpc : q.rip = r.rip := by
    change (execute ([Crypto.X25519.Mul.X86_64.reserve] ++ sharedBody) a).rip =
      (execute ([Crypto.X25519.Mul.X86_64.reserve] ++ sharedBody) b).rip
    rw [linear_address a ([Crypto.X25519.Mul.X86_64.reserve] ++ sharedBody) (by decide +kernel) qlive,
      linear_address b ([Crypto.X25519.Mul.X86_64.reserve] ++ sharedBody) (by decide +kernel) rlive, pc]
  have qstack : q.regs.get .rsp = r.regs.get .rsp := by
    exact cancel72 _ _ (qsp.trans (aligned.stack.trans rsp.symm))
  have commuteS := reserve_permutation s liveS
  have commuteT := reserve_permutation t liveT
  have code : program = ([Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation) ++
      sharedBody ++ ([zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit) := by rfl
  have preLiveS : (execute ([Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation) s).ms = none := by
    rw [commuteS, execute_append]
    change (step Crypto.X25519.Mul.X86_64.reserve a).ms = none
    rw [Crypto.X25519.Mul.X86_64.reserve_effect a la]
    exact la
  have preLiveT : (execute ([Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation) t).ms = none := by
    rw [commuteT, execute_append]
    change (step Crypto.X25519.Mul.X86_64.reserve b).ms = none
    rw [Crypto.X25519.Mul.X86_64.reserve_effect b lb]
    exact lb
  have pretrace : publicEvents ([Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation) s =
      publicEvents ([Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation) t := by
    refine pure_observe ?_ (by decide +kernel) same.pc preLiveS preLiveT
    intro i hi u
    simp only [List.mem_append, List.mem_singleton, argumentPermutation, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h | h <;> subst i <;> rfl
  rw [code, publicEvents_append, publicEvents_append]
  conv_rhs => rw [publicEvents_append, publicEvents_append]
  rw [pretrace, commuteS, commuteT, execute_append, execute_append,
    old_prefix_shared aligned la lb leftS rightS leftT rightT]
  simp only [execute_append, commuteS, commuteT] 
  change _ ++ publicEvents ([zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit) q =
    _ ++ publicEvents ([zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit) r
  congr 1
  let suffix := [zeroStatus, Crypto.X25519.Mul.X86_64.restore]
  let fq := execute suffix q
  let fr := execute suffix r
  have qzero := zero_status q qlive
  have rzero := zero_status r rlive
  have flive : fq.ms = none := by
    change (step Crypto.X25519.Mul.X86_64.restore (step zeroStatus q)).ms = none
    rw [Crypto.X25519.Mul.X86_64.restore_effect _ qzero.2.1]
    exact qzero.2.1
  have glive : fr.ms = none := by
    change (step Crypto.X25519.Mul.X86_64.restore (step zeroStatus r)).ms = none
    rw [Crypto.X25519.Mul.X86_64.restore_effect _ rzero.2.1]
    exact rzero.2.1
  have fp : fq.rip = fr.rip := by
    rw [linear_address q suffix (by decide +kernel) flive,
      linear_address r suffix (by decide +kernel) glive, qpc]
  have fs : fq.regs.get .rsp = fr.regs.get .rsp := by
    change (step Crypto.X25519.Mul.X86_64.restore (step zeroStatus q)).regs.get .rsp =
      (step Crypto.X25519.Mul.X86_64.restore (step zeroStatus r)).regs.get .rsp
    rw [Crypto.X25519.Mul.X86_64.restore_effect _ qzero.2.1,
      Crypto.X25519.Mul.X86_64.restore_effect _ rzero.2.1]
    simp only [Regs.get_set_same, qzero.2.2.1, rzero.2.2.1, qstack]
  change publicEvents (suffix ++ [returnInstr]) q = publicEvents (suffix ++ [returnInstr]) r
  rw [publicEvents_append, publicEvents_append]
  have pure : publicEvents suffix q = publicEvents suffix r := by
    apply pure_observe (fun i hi u => ?_) (by decide +kernel) qpc flive glive
    simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  rw [pure]
  congr 1
  simp [publicEvents, fp, fs, localAccesses, returnInstr,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]
  exact ⟨fp, fs⟩

end Crypto.Ed25519.FeMul.X86_64
