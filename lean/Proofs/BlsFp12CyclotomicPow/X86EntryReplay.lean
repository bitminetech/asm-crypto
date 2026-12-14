import Proofs.BlsFp12CyclotomicPow.X86Entry
import Proofs.BlsFp12CyclotomicPow.X86BranchEffects

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1100000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution)
open Crypto.HMACSHA256.X86_64 (saveRegister saveSlots)
open Crypto.KzgBitReversal.X86_64 (move test)

theorem grants_append (a : Authority) (front back : List Instr) (s : Cpu) :
    Grants a (front ++ back) s ↔ Grants a front s ∧ Grants a back (execute front s) := by
  induction front generalizing s with
  | nil => simp [Grants, execute]
  | cons i is ih => simp only [List.cons_append, Grants, ih, execute, List.foldl_cons, and_assoc]

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      X86.canonical p = true ∧ a.writable p) :
    Grants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change Grants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

theorem capture_grants {base : Val} (c : Invocation base) : Grants c.authority capture c.cpu := by
  rw [capture_partition, grants_append, callerEnter, grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have bound : i < 48 := fits
    have address : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stack c.cpu).base + BitVec.ofNat 64 (3552 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 3560; omega))
  · change Grants c.authority [move .rbx .rdx, move .rbp .rdi, Crypto.Poly1305.X86_64.loadWord .r12 .rsi 0 3]
      (execute (callerEnter 584#64 7) c.cpu)
    rw [caller_enter_execution _ _ _ c.live]
    let q := enteredCaller c.cpu 584#64 7
    have running : q.ms = none := c.live
    let mid := step (move .rbp .rdi) (step (move .rbx .rdx) q)
    have inPtr : mid.regs.get .rsi = (exponentRegion c.cpu).base := by
      obtain ⟨_, _, regs, _⟩ := Crypto.Poly1305.X86_64.entered_caller_state c.cpu 584#64 7
      rw [show mid = moveState (moveState q .rbx .rdx) .rbp .rdi by
        unfold mid
        rw [move_eval q .rbx .rdx running, move_eval (moveState q .rbx .rdx) .rbp .rdi running]]
      simp (config := {decide := true}) [moveState, q, regs, exponentRegion, Regs.get_set_ne]
    refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[⟨false, (exponentRegion c.cpu).base, 8⟩], ?_, ?_⟩, trivial⟩
    · change some ([⟨false, (Crypto.ChaCha20.X86_64.fromReg .rsi).addr mid (mid.rip + 3#64), 8⟩] : List DataAccess) =
        some ([⟨false, (exponentRegion c.cpu).base, 8⟩] : List DataAccess)
      simp [Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, inPtr]
    · intro access belongs p hit
      obtain rfl := List.mem_singleton.mp belongs
      obtain ⟨j, fits, rfl⟩ := hit
      exact c.readExponent _ (caller_region_contains_offset _ c.exponentValid j fits)

theorem capture_run {base : Val} (c : Invocation base) :
    Path c.cpu c.authority c.cpu (observations capture c.cpu) (captureState c.cpu) ∧
      Placed c.cpu (captureState c.cpu) c.authority ∧ Captured c.cpu (captureState c.cpu) := by
  have captured := capture_effect c
  have run := scalar_observations scalarFragments.1
    (show c.cpu.rip = c.cpu.rip + BitVec.ofNat 64 0 by simp)
    (capture_grants c) captured.live c.placed
  exact ⟨by simpa using Path.wrapper run (.nil _), LinkedReplay.placed run c.placed, captured⟩

theorem wrapper_canonical {start curr : Cpu} {a : Authority} (placed : Placed start curr a)
    (off : Nat) (inside : off < Crypto.Keccak256.byteLength x86Instructions) :
    canonical (start.rip + BitVec.ofNat 64 off) = true :=
  ((placed.execute .wrapper).code _ inside).1

theorem dispatch_run {base : Val} (c : Invocation base) {s : Cpu}
    (captured : Captured c.cpu s) (placed : Placed c.cpu s c.authority) :
    let out := execute dispatch s
    Path c.cpu c.authority s
      [(c.cpu.rip + 0x1a#64, test .r12, []), (c.cpu.rip + 0x1d#64, ⟨.jcc .ne 0x20e#64, 6⟩, [])] out ∧ Placed c.cpu out c.authority ∧
      Pointers c.cpu out ∧ out.ms = none ∧ out.mem = s.mem ∧
      out.rip = c.cpu.rip + (if exponent c.cpu = 0#64 then 0x23#64 else 0x231#64) := by
  let testOp := test .r12
  let branch : Instr := ⟨.jcc .ne 0x20e#64, 6⟩
  let mid := step testOp s
  have testDecode : decodeAt 0x1a = some testOp := by decide +kernel
  have testForm : WrapperForm testOp := .scalar ⟨.bin .test .q (.reg .r12) (.reg .r12), rfl⟩
  have front := step_at placed captured.live captured.pc (by decide) (by decide +kernel)
    testDecode testForm (show observed s testOp = some [] from rfl) (by simp)
  have midShape := step_test_reg_reg (s := s) (len := 3) .q .r12 .r12 captured.live
  have midPC : mid.rip = c.cpu.rip + BitVec.ofNat 64 0x1d := by
    change (step testOp s).rip = _
    rw [show testOp = ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ from rfl, midShape, captured.pc, BitVec.add_assoc]
    rfl
  have midLive : mid.ms = none := by
    change (step testOp s).ms = _
    rw [show testOp = ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ from rfl, midShape]
    exact captured.live
  have tail := step_at (LinkedReplay.placed front placed) midLive midPC (by decide) (by decide +kernel)
    linked_sites.1 (.branch .ne 0x20e#64 6 rfl) (show observed mid branch = some [] from rfl) (by simp)
  have run := front.append tail
  have target : canonical (s.rip + 0x217#64) = true := by
    rw [captured.pc, BitVec.add_assoc]
    exact wrapper_canonical placed 0x231 (by decide +kernel)
  obtain ⟨pc, regs, mem, live⟩ := dispatch_effect s captured.live target
  change (execute dispatch s).rip = _ at pc
  change (execute dispatch s).regs = _ at regs
  refine ⟨?_, LinkedReplay.placed run placed, ?_, live, mem, ?_⟩
  · simpa [captured.pc, show (step testOp s).rip = _ from midPC, testOp] using Path.wrapper run (.nil _)
  · exact ⟨congrArg (·.get .rbx) regs |>.trans captured.pointers.output,
      congrArg (·.get .rbp) regs |>.trans captured.pointers.operand,
      congrArg (·.get .r12) regs |>.trans captured.pointers.word,
      congrArg (·.get .rsp) regs |>.trans captured.pointers.stack⟩
  · rw [pc, captured.pc, captured.pointers.word]
    by_cases zero : exponent c.cpu = 0#64 <;> simp [zero, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.X86_64
