import Proofs.Ed25519FeMul.X86Program
import Proofs.X25519Mul.X86Serial
import Proofs.Ed25519FeMul.ExactArithmetic

namespace Crypto.Ed25519.FeMul.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (step_move)

theorem permutation_facts (s : Cpu) (live : s.ms = none) :
    let t := execute argumentPermutation s
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧
    t.regs.get .rdi = s.regs.get .rdx ∧ t.regs.get .rsi = s.regs.get .rdi ∧
    t.regs.get .rdx = s.regs.get .rsi := by
  simp only [argumentPermutation, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [step_move, live, Regs.get_set_ne, Regs.get_set_same]

private theorem reserve_permutation (s : Cpu) (live : s.ms = none) :
    execute ([Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation) s =
      execute (argumentPermutation ++ [Crypto.X25519.Mul.X86_64.reserve]) s := by
  simp (config := {decide := true}) [argumentPermutation, execute, Crypto.X25519.Mul.X86_64.reserve_effect,
    step_move, live, Crypto.X25519.Mul.X86_64.stackBase, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, Regs.set, Regs.get]

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

private theorem zero_status (s : Cpu) (live : s.ms = none) :
    let t := step zeroStatus s
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rax = 0 := by
  dsimp only
  rw [zeroStatus, step_xor_reg_reg .d _ _ live]
  simp (config := {decide := true}) [live, Regs.get_set_ne, Regs.get_set_same, Value.writeView, Value.trunc]

theorem status_exit (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64)) = true) :
    let t := execute ([zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit) s
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp + 72#64 + 8#64 ∧
      t.regs.get .rax = 0 ∧ t.rip = s.mem.readSize .q (s.regs.get .rsp + 72#64) := by
  obtain ⟨mem, active, sp, status⟩ := zero_status s live
  let a := step zeroStatus s
  let b := step Crypto.X25519.Mul.X86_64.restore a
  have restored := Crypto.X25519.Mul.X86_64.restore_effect a active
  have bMem : b.mem = s.mem := by rw [show b = step _ a from rfl, restored]; exact mem
  have bSP : b.regs.get .rsp = s.regs.get .rsp + 72#64 := by
    rw [show b = step _ a from rfl, restored]
    simp (config := {decide := true}) [Regs.get_set_same, sp]; bv_omega
  have bRax : b.regs.get .rax = 0 := by
    rw [show b = step _ a from rfl, restored]
    simpa (config := {decide := true}) [Regs.get_set_ne] using status
  have bLive : b.ms = none := by rw [show b = step _ a from rfl, restored]; exact active
  have bTarget : canonical (b.mem.readSize .q (b.regs.get .rsp)) = true := by rw [bMem, bSP]; exact target
  have stopped : b.stopped = false := by simp [Cpu.stopped, bLive]
  change let t := step Crypto.ChaCha20.X86_64.returnInstr b
    t.mem = _ ∧ t.ms = _ ∧ t.regs.get .rsp = _ ∧ t.regs.get .rax = _ ∧ t.rip = _
  rw [Crypto.ChaCha20.X86_64.return_effect b stopped bTarget]
  simp (config := {decide := true}) [bMem, bSP, bRax, bLive, Regs.get_set_ne, Regs.get_set_same]

def sharedBody : List Instr := Crypto.X25519.Mul.X86_64.entry.drop 1 ++
  Crypto.X25519.Mul.X86_64.product ++ Crypto.X25519.Mul.X86_64.scaledHigh ++
  Crypto.X25519.Mul.X86_64.addLow ++ Crypto.X25519.Mul.X86_64.foldTop ++
  Crypto.X25519.Mul.X86_64.foldLast ++ Crypto.X25519.Mul.X86_64.stores

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem program_schedule (s : Cpu) (live : s.ms = none) :
    execute program s = execute ([zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit)
      (execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] (execute argumentPermutation s))) := by
  have commute := reserve_permutation s live
  simp only [Crypto.Poly1305.X86_64.execute_append] at commute
  have code : program = [Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation ++
      sharedBody ++ [zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit := by rfl
  rw [code]
  simp only [List.append_assoc, Crypto.Poly1305.X86_64.execute_append]
  rw [commute]

set_option maxRecDepth 16384 in
theorem old_body_schedule (s : Cpu) :
    execute Crypto.X25519.Mul.X86_64.body s = execute [Crypto.X25519.Mul.X86_64.restore]
      (execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] s)) := by
  have code : Crypto.X25519.Mul.X86_64.body = [Crypto.X25519.Mul.X86_64.reserve] ++
      sharedBody ++ [Crypto.X25519.Mul.X86_64.restore] := by rfl
  rw [code]
  simp only [List.append_assoc, Crypto.Poly1305.X86_64.execute_append]

private theorem execute_one (i : Instr) (s : Cpu) : execute [i] s = step i s := rfl

attribute [local irreducible] execute sharedBody

set_option maxRecDepth 16384 in
theorem before_exit (s : Cpu) (live : s.ms = none)
    (left : Crypto.X25519.Mul.X86_64.SpanOutside (s.regs.get .rsi) (Crypto.X25519.Mul.X86_64.stackBase s))
    (right : Crypto.X25519.Mul.X86_64.SpanOutside (s.regs.get .rdx) (Crypto.X25519.Mul.X86_64.stackBase s)) :
    let q := execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] s)
    q.mem = Crypto.X25519.Mul.X86_64.writes (Crypto.X25519.Mul.X86_64.productStack s)
      (s.regs.get .rdi) (Crypto.X25519.Mul.X86_64.nthWord (Crypto.X25519.Mul.X86_64.answer s)) 4 ∧
    q.regs.get .rsp + 72#64 = s.regs.get .rsp ∧ q.ms = none := by
  let q := execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] s)
  have old := Crypto.X25519.Mul.X86_64.body_effect s live left right
  rw [old_body_schedule, execute_one] at old
  change Crypto.X25519.Mul.X86_64.BodyResult s (step Crypto.X25519.Mul.X86_64.restore q) at old
  have qLive : q.ms = none := by
    by_contra notLive
    have stopped : q.stopped = true := by cases h : q.ms <;> simp_all [Cpu.stopped]
    have same : step Crypto.X25519.Mul.X86_64.restore q = q := by simp [step, stopped]
    rw [same] at old
    exact notLive old.live
  have restored := Crypto.X25519.Mul.X86_64.restore_effect q qLive
  rw [restored] at old
  refine ⟨old.memory, ?_, qLive⟩
  simpa only [Regs.get_set_same] using old.stack

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem serial_effect (s : Cpu) (live : s.ms = none)
    (left : Crypto.X25519.Mul.X86_64.SpanOutside
      ((execute argumentPermutation s).regs.get .rsi)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s)))
    (right : Crypto.X25519.Mul.X86_64.SpanOutside
      ((execute argumentPermutation s).regs.get .rdx)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s)))
    (returnCanonical : canonical ((execute argumentPermutation s).mem.readSize .q
      ((execute argumentPermutation s).regs.get .rsp)) = true)
    (linkOutside : ∀ i : Fin 8, 32 ≤ (((execute argumentPermutation s).regs.get .rsp +
      BitVec.ofNat 64 i.val - (execute argumentPermutation s).regs.get .rdi)).toNat) :
    let t := execute argumentPermutation s
    let out := execute program s
    out.mem = Crypto.X25519.Mul.X86_64.writes (Crypto.X25519.Mul.X86_64.productStack t)
      (t.regs.get .rdi) (Crypto.X25519.Mul.X86_64.nthWord (Crypto.X25519.Mul.X86_64.answer t)) 4 ∧
    out.regs.get .rsp = t.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0 ∧
    out.rip = t.mem.readSize .q (t.regs.get .rsp) ∧ out.ms = none := by
  let t := execute argumentPermutation s
  let q := execute sharedBody (execute [Crypto.X25519.Mul.X86_64.reserve] t)
  have facts := permutation_facts s live
  have tLive : t.ms = none := facts.2.2.1
  obtain ⟨mem,sp,active⟩ := before_exit t tLive left right
  have apart (i : Fin 8) : 64 ≤ (t.regs.get .rsp + BitVec.ofNat 64 i.val -
      Crypto.X25519.Mul.X86_64.stackBase t).toNat := by
    let p := t.regs.get .rsp
    let j := BitVec.ofNat 64 i.val
    have delta : p + j - (p - 72#64) = j + 72#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      calc
        _ = (p + -p) + (j + 72#64) := by ac_rfl
        _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]
    change 64 ≤ (p + j - (p - 72#64)).toNat
    rw [delta, BitVec.toNat_add]
    have h := i.isLt
    simp only [j, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    omega
  have link : q.mem.readSize .q (q.regs.get .rsp + 72#64) = t.mem.readSize .q (t.regs.get .rsp) := by
    rw [sp, mem, Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64,
      Crypto.X25519.Mul.X86_64.writes_byteView, Crypto.X25519.Mul.X86_64.productStack,
      Crypto.X25519.Mul.X86_64.writes_byteView]
    exact Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun i =>
      (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (linkOutside i)).trans
        (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (apart i)))
  have target : canonical (q.mem.readSize .q (q.regs.get .rsp + 72#64)) = true := link.symm ▸ returnCanonical
  have out := status_exit q active target
  rw [program_schedule s live]
  change _ at out
  obtain ⟨outMem,outLive,outSP,outStatus,outPC⟩ := out
  refine ⟨outMem.trans mem, ?_, outStatus, outPC.trans link, outLive⟩
  rw [outSP, sp]

theorem answer_exact (s : Cpu) (live : s.ms = none) :
    (Crypto.X25519.Mul.X86_64.answer (execute argumentPermutation s)).bytes =
      reference (Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rdi)).bytes
        (Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rsi)).bytes := by
  obtain ⟨mem,sp,active,out,left,right⟩ := permutation_facts s live
  have a : Crypto.X25519.Add.X86_64.memoryWords (execute argumentPermutation s)
      ((execute argumentPermutation s).regs.get .rsi) =
      Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rdi) := by
    simp only [Crypto.X25519.Add.X86_64.memoryWords, mem, left]
  have b : Crypto.X25519.Add.X86_64.memoryWords (execute argumentPermutation s)
      ((execute argumentPermutation s).regs.get .rdx) =
      Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rsi) := by
    simp only [Crypto.X25519.Add.X86_64.memoryWords, mem, right]
  unfold Crypto.X25519.Mul.X86_64.answer Crypto.X25519.Mul.X86_64.inputA Crypto.X25519.Mul.X86_64.inputB
  rw [a,b]
  exact scaled_reduction_exact (Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rdi))
    (Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rsi))

end Crypto.Ed25519.FeMul.X86_64
