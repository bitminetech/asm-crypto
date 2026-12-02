import Proofs.AES128CTR.X86PublicFragment

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (AccessForm)
open Crypto.Poly1305.X86_64 (DataPermitted)

def sboxPC (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 (sboxOffset + offset)

theorem sbox_at (base : Val) (offset : Nat) :
    sboxPC base offset = CtrRoutine.sbox.address base + BitVec.ofNat 64 offset := by
  unfold sboxPC CtrRoutine.address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

def wordWindow (reg : GPR) (size : Nat) (write : Bool) (f : AccessForm) : Bool :=
  (f.ea.base == some reg) && f.ea.index.isNone && !f.ea.ripRel && f.ea.seg.isNone &&
    f.write == write && f.bytes == 8 && decide (f.ea.disp.toNat + 8 ≤ size)

theorem word_window_grant (a : Authority) (s : Cpu) (reg : GPR) (size : Nat) (write : Bool) (f : AccessForm)
    (shape : wordWindow reg size write f = true)
    (grant : ∀ off, off + 8 ≤ size → DataPermitted a ⟨write, s.regs.get reg + BitVec.ofNat 64 off, 8⟩) :
    DataPermitted a (f.eval s 0) := by
  have fields := shape
  simp only [wordWindow, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at fields
  obtain ⟨⟨⟨⟨⟨⟨base, index⟩, rel⟩, seg⟩, dir⟩, bytes⟩, inside⟩ := fields
  have ptr : f.ea.base = some reg := by
    cases same : f.ea.base with
    | none => simp [same] at base
    | some r =>
      have regMatch : (r == reg) = true := by simpa [same] using base
      cases r <;> cases reg <;> first | rfl | cases regMatch
  have noIndex := Option.isNone_iff_eq_none.mp index
  have noSegment := Option.isNone_iff_eq_none.mp seg
  have bitvec : BitVec.ofNat 64 f.ea.disp.toNat = f.ea.disp := BitVec.ofNat_toNat 64 f.ea.disp
  simpa only [AccessForm.eval, Ea.addr, Ea.offset, ptr, noIndex, noSegment, rel, if_false, Bool.false_eq_true,
    dir, bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, bitvec] using grant f.ea.disp.toNat inside

theorem data_grants_of_window (a : Authority) (s : Cpu) (ops : List Instr) (reg : GPR) (size : Nat) (write : Bool)
    (fixed : ops.all (fixedOperands [reg]) = true)
    (ranges : ops.all (fun i => ((ctrAccessForms i).getD []).all (wordWindow reg size write)) = true)
    (grant : ∀ off, off + 8 ≤ size → DataPermitted a ⟨write, s.regs.get reg + BitVec.ofNat 64 off, 8⟩) :
    DataGrants a ops s :=
  DataGrants.of_fixed _ _ _ fixed (fun i hit f hf =>
    word_window_grant a s reg size write f (List.all_eq_true.mp (List.all_eq_true.mp ranges i hit) f hf) grant)

private def coefficient (offset : Nat) (f : AccessForm) : Bool :=
  (f.ea.base == some .rsp) && (f.ea.index == some .rcx) && (f.ea.scale == .s8) &&
    !f.ea.ripRel && f.ea.seg.isNone && !f.write && f.bytes == 8 && f.ea.disp == BitVec.ofNat 64 offset

private theorem coefficient_grant (a : Authority) (s : Cpu) (offset : Nat) (f : AccessForm)
    (shape : coefficient offset f = true) (read : DataPermitted a ⟨false, coefficientAddress s offset, 8⟩) :
    DataPermitted a (f.eval s 0) := by
  have fields := shape
  simp only [coefficient, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at fields
  obtain ⟨⟨⟨⟨⟨⟨⟨base, index⟩, scale⟩, rel⟩, seg⟩, write⟩, bytes⟩, disp⟩ := fields
  have baseReg : f.ea.base = some .rsp := by
    cases h : f.ea.base with
    | none => simp [h] at base
    | some r => cases r <;> first | rfl | (simp [h] at base; cases base)
  have indexReg : f.ea.index = some .rcx := by
    cases h : f.ea.index with
    | none => simp [h] at index
    | some r => cases r <;> first | rfl | (simp [h] at index; cases index)
  have scaleEight : f.ea.scale = .s8 := by cases h : f.ea.scale <;> first | rfl | (rw [h] at scale; cases scale)
  have noSeg := Option.isNone_iff_eq_none.mp seg
  simpa only [AccessForm.eval, Ea.addr, Ea.offset, baseReg, indexReg, scaleEight, Scale.toVal, rel, noSeg, Bool.false_eq_true,
    if_false, write, bytes, disp, coefficientAddress] using read

private theorem multiply_data (a : Authority) (s : Cpu) (site : Fin 4)
    (scratch : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩)
    (read : DataPermitted a ⟨false, coefficientAddress s (multiplyDisplacements.get site), 8⟩) :
    DataGrants a (multiplyBody (multiplyDisplacements.get site)) s := by
  apply DataGrants.of_fixed _ _ [.rsp, .rcx] (by fin_cases site <;> decide +kernel)
  intro i present f found
  have shape : (multiplyBody (multiplyDisplacements.get site)).all
      (fun j => ((ctrAccessForms j).getD []).all (fun x => wordWindow .rsp 64 false x || coefficient (multiplyDisplacements.get site) x)) = true := by
    fin_cases site <;> decide +kernel
  have test := List.all_eq_true.mp (List.all_eq_true.mp shape i present) f found
  simp only [Bool.or_eq_true] at test
  rcases test with first | second
  · exact word_window_grant a s .rsp 64 false f first scratch
  · exact coefficient_grant a s _ f second read

def sboxMultiplyOffset (site : Fin 4) : Nat := (#v[0x169, 0x3d4, 0x6e0, 0x7b0] : Vector Nat 4).get site

private def multiplyLatchOffset (site : Fin 4) : Nat :=
  sboxMultiplyOffset site + (if multiplyDisplacements.get site < 128 then 128 else 131)

set_option maxRecDepth 8192 in
theorem sbox_multiply_fragments_checked (site : Fin 4) :
    checkFragment .sbox (sboxMultiplyOffset site) (multiplyBody (multiplyDisplacements.get site)) = true ∧
      checkFragment .sbox (multiplyLatchOffset site) (multiplyBranch (multiplyDisplacements.get site)) = true := by
  fin_cases site <;> decide +kernel

private theorem multiply_branch_data (s : Cpu) (a : Authority) (offset : Nat) :
    DataGrants a (multiplyBranch offset) s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩

private def multiplyStepEvents (s : Cpu) (offset : Nat) : List Crypto.X86_64.Event :=
  observations (multiplyBody offset) s ++ observations (multiplyBranch offset) (runMultiplyBody s offset)

def multiplicationEvents (s : Cpu) (offset : Nat) : Nat → List Crypto.X86_64.Event
  | 0 => []
  | n + 1 => multiplyStepEvents s offset ++ multiplicationEvents (runMultiplyStep s offset) offset n

set_option maxRecDepth 8192 in
private theorem multiplication_step_native (base : Val) (a : Authority) (s : Cpu) (site : Fin 4) (i : Fin 8)
    (pc : s.rip = sboxPC base (sboxMultiplyOffset site))
    (index : s.regs.get .rcx = BitVec.ofNat 64 i.val) (live : s.ms = none) (dest : canonical s.rip = true)
    (scratch : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩)
    (coefficient : DataPermitted a ⟨false, coefficientAddress s (multiplyDisplacements.get site), 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (multiplyStepEvents s (multiplyDisplacements.get site)) (runMultiplyStep s (multiplyDisplacements.get site)) ∧
      (multiplyStepEvents s (multiplyDisplacements.get site)).length = 39 := by
  let offset := multiplyDisplacements.get site
  let body := runMultiplyBody s offset
  obtain ⟨_, _, active, _, _, count, cursor⟩ := multiply_body_effect s live offset
  have front := fragment_observed (sbox_multiply_fragments_checked site).1 (pc.trans (sbox_at base _))
    code entry (multiply_data a s site scratch coefficient) active
  have atLatch : body.rip = sboxPC base (multiplyLatchOffset site) := by
    rw [show body.rip = _ from cursor, pc]
    by_cases short : offset < 128 <;>
      simp only [sboxPC, multiplyLatchOffset, offset, short, if_true, if_false, BitVec.ofNat_add, BitVec.add_assoc]
  have cycle := multiply_step_effect s offset i live index dest
  have back := fragment_observed (sbox_multiply_fragments_checked site).2 (atLatch.trans (sbox_at base _))
    (front.keeps_code entry code) entry (multiply_branch_data body a offset) cycle.2.2.2.2.2.2.1
  refine ⟨front.append back, ?_⟩
  simp only [multiplyStepEvents, List.length_append, observations_length]
  fin_cases site <;> decide +kernel

attribute [local irreducible] runMultiplyStep

set_option maxRecDepth 8192 in
theorem multiplication_native_observed (base : Val) (a : Authority) (s : Cpu) (site : Fin 4) (n : Nat) (fits : n ≤ 8)
    (pc : s.rip = sboxPC base (sboxMultiplyOffset site)) (index : 0 < n → s.regs.get .rcx = BitVec.ofNat 64 (n - 1))
    (live : s.ms = none) (dest : canonical s.rip = true)
    (scratch : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩)
    (coeff : ∀ i : Fin 8, DataPermitted a
      ⟨false, s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 (multiplyDisplacements.get site), 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (multiplicationEvents s (multiplyDisplacements.get site) n)
      (runMultiplication s (multiplyDisplacements.get site) n) ∧
      (multiplicationEvents s (multiplyDisplacements.get site) n).length = 39 * n := by
  induction n generalizing s with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let offset := multiplyDisplacements.get site
    let next := runMultiplyStep s offset
    have start : s.regs.get .rcx = BitVec.ofNat 64 i.val := index (by omega)
    have read : DataPermitted a ⟨false, coefficientAddress s offset, 8⟩ := by
      rw [coefficientAddress, start, ← BitVec.ofNat_mul, Nat.mul_comm i.val 8]
      exact coeff i
    obtain ⟨front, headSize⟩ := multiplication_step_native base a s site i pc start live dest scratch read code entry
    obtain ⟨_, _, dec, sp, _, _, running, cursor⟩ := multiply_step_effect s offset i live start dest
    cases n with
    | zero => simpa only [multiplicationEvents, List.append_nil] using And.intro front headSize
    | succ n =>
      have other : i ≠ 0 := fun eq => by have := congrArg Fin.val eq; simp [i] at this
      have nextPC : next.rip = sboxPC base (sboxMultiplyOffset site) := by rw [show next.rip = _ from cursor, if_neg other, pc]
      have nextDest : canonical next.rip = true := by rw [nextPC, ← pc]; exact dest
      have nextIndex : 0 < n + 1 → next.regs.get .rcx = BitVec.ofNat 64 (n + 1 - 1) := by
        intro _
        rw [show next.regs.get .rcx = _ from dec, start]
        change BitVec.ofNat 64 (n + 1) - 1#64 = _
        rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_sub_cancel]
      obtain ⟨back, tailSize⟩ := ih next (by omega) nextPC nextIndex running nextDest
        (fun off inside => by rw [show next.regs.get .rsp = _ from sp]; exact scratch off inside)
        (fun j => by rw [show next.regs.get .rsp = _ from sp]; exact coeff j) (front.keeps_code entry code)
      exact ⟨front.append back, by rw [multiplicationEvents, List.length_append, headSize, tailSize, Nat.mul_succ]; omega⟩

theorem multiplication_native (base : Val) (a : Authority) (s : Cpu) (site : Fin 4) (n : Nat) (fits : n ≤ 8)
    (pc : s.rip = sboxPC base (sboxMultiplyOffset site)) (index : 0 < n → s.regs.get .rcx = BitVec.ofNat 64 (n - 1))
    (live : s.ms = none) (dest : canonical s.rip = true)
    (scratch : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩)
    (coeff : ∀ i : Fin 8, DataPermitted a
      ⟨false, s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 (multiplyDisplacements.get site), 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (runMultiplication s (multiplyDisplacements.get site) n) ∧ events.length = 39 * n :=
  ⟨_, multiplication_native_observed base a s site n fits pc index live dest scratch coeff code entry⟩

private theorem latch_public (offset : Nat) {s t : Cpu} (pc : s.rip = t.rip) (left : s.ms = none) (right : t.ms = none) :
    observations (multiplyBranch offset) s = observations (multiplyBranch offset) t := by
  have stepPC (u : Cpu) (live : u.ms = none) : (step ⟨.un .dec .q (.reg .rcx), 3⟩ u).rip = u.rip + 3#64 := by
    rw [step_dec_reg .q .rcx live]
  change [(s.rip, _, []), ((step ⟨.un .dec .q (.reg .rcx), 3⟩ s).rip, _, [])] =
    [(t.rip, _, []), ((step ⟨.un .dec .q (.reg .rcx), 3⟩ t).rip, _, [])]
  rw [stepPC s left, stepPC t right, pc]

set_option maxRecDepth 8192 in
theorem multiplication_public_trace (site : Fin 4) (n : Nat) (fits : n ≤ 8) {s t : Cpu}
    (same : PublicRegisters [.rsp, .rcx] s t)
    (index : 0 < n → s.regs.get .rcx = BitVec.ofNat 64 (n - 1))
    (liveS : s.ms = none) (liveT : t.ms = none) (dest : canonical s.rip = true) :
    multiplicationEvents s (multiplyDisplacements.get site) n = multiplicationEvents t (multiplyDisplacements.get site) n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    let offset := multiplyDisplacements.get site
    let i : Fin 8 := ⟨n, by omega⟩
    have indexS : s.regs.get .rcx = BitVec.ofNat 64 i.val := index (by omega)
    have indexT : t.regs.get .rcx = BitVec.ofNat 64 i.val :=
      (same.values .rcx (by simp)).symm.trans indexS
    have bodyS := (multiply_body_effect s liveS offset).2.2.1
    have bodyT := (multiply_body_effect t liveT offset).2.2.1
    have check : checkPublicFragment [.rsp, .rcx] (multiplyBody offset) = true := by fin_cases site <;> decide +kernel
    obtain ⟨first, mid⟩ := public_fragment same check bodyS bodyT
    have latch := latch_public offset mid.pc bodyS bodyT
    have headEq := congrArg₂ List.append first latch
    obtain ⟨_, _, decS, stackS, _, _, runningS, cursorS⟩ := multiply_step_effect s offset i liveS indexS dest
    obtain ⟨_, _, decT, stackT, _, _, runningT, cursorT⟩ := multiply_step_effect t offset i liveT indexT (same.pc ▸ dest)
    let nextS := runMultiplyStep s offset
    let nextT := runMultiplyStep t offset
    have nextPC : nextS.rip = nextT.rip := by rw [cursorS, cursorT, same.pc]
    have stable : PublicRegisters [.rsp, .rcx] nextS nextT := by
      refine ⟨nextPC, ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact stackS.trans ((same.values .rsp (by simp)).trans stackT.symm)
      · rw [decS, decT, same.values .rcx (by simp)]
    have nextIndex : 0 < n → nextS.regs.get .rcx = BitVec.ofNat 64 (n - 1) := by
      intro more
      rw [decS, indexS]
      change BitVec.ofNat 64 n - 1#64 = _
      have plus : n = n - 1 + 1 := by omega
      nth_rw 1 [plus]
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have nextDest : 0 < n → canonical nextS.rip = true := by
      intro more
      have cont : i ≠ 0 := fun eq => by have := congrArg Fin.val eq; simp [i] at this; omega
      rw [cursorS, if_neg cont]
      exact dest
    rw [multiplicationEvents, multiplicationEvents]
    cases n with
    | zero => exact congrArg (· ++ []) headEq
    | succ n =>
      exact congrArg₂ List.append headEq (ih (by omega) stable nextIndex runningS runningT (nextDest (by omega)))

end Crypto.AES128CTR.X86_64
