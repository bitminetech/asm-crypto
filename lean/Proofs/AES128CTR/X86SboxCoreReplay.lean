import Proofs.AES128CTR.X86SboxMultiplyReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted)

structure SboxWorkspacePermissions (a : Authority) (s : Cpu) : Prop where
  read : ∀ off, off + 8 ≤ 320 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩
  write : ∀ off, off + 8 ≤ 320 → DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩

def sboxOperationEvents (s : Cpu) : SboxOperation → List Crypto.X86_64.Event
  | .square => observations squareCode s
  | .store slot => observations (storeScratchCode (workspaceOffset slot)) s
  | .multiply slot =>
    observations multiplyPrep s ++ multiplicationEvents (execute multiplyPrep s) (workspaceOffset slot) 8

private def sboxOperationsEvents (s : Cpu) : List SboxOperation → List Crypto.X86_64.Event
  | [] => []
  | op :: tail => sboxOperationEvents s op ++ sboxOperationsEvents (runSboxOperation s op) tail

def sboxCoreEvents (s : Cpu) : List Crypto.X86_64.Event := sboxOperationsEvents s sboxOperations

private def checkSboxOperation (off : Nat) : SboxOperation → Bool
  | .square => checkFragment .sbox off squareCode
  | .store slot => checkFragment .sbox off (storeScratchCode (workspaceOffset slot))
  | .multiply slot =>
    checkFragment .sbox off multiplyPrep &&
      (List.finRange 4).any (fun site =>
        decide (sboxMultiplyOffset site = off + 29 ∧ multiplyDisplacements.get site = workspaceOffset slot))

private def checkSboxCore (off : Nat) : List SboxOperation → Bool
  | [] => true
  | op :: tail => checkSboxOperation off op && checkSboxCore (off + sboxSpan op) tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem sbox_core_fragments_checked : checkSboxCore 0x7d sboxOperations = true := by decide +kernel

private theorem sbox_pc_plus (base : Val) (off len : Nat) :
    sboxPC base off + BitVec.ofNat 64 len = sboxPC base (off + len) := by
  simp only [sboxPC, BitVec.ofNat_add, BitVec.add_assoc]

private theorem prepare_data (a : Authority) (s : Cpu) : DataGrants a multiplyPrep s := by
  apply DataGrants.of_fixed _ _ [] (by decide +kernel)
  intro i found f member
  have checks : multiplyPrep.all (fun op => ((ctrAccessForms op).getD []).isEmpty) = true := by decide +kernel
  have empty := List.isEmpty_iff.mp (List.all_eq_true.mp checks i found)
  rw [empty] at member
  exact False.elim (List.not_mem_nil member)

set_option maxRecDepth 8192 in
private theorem sbox_multiply_operation_native (base : Val) (a : Authority) (s : Cpu) (off : Nat) (slot : Fin 5)
    (live : s.ms = none) (pc : s.rip = sboxPC base off)
    (canonical : canonical (s.rip + 29#64) = true)
    (checked : checkSboxOperation off (.multiply slot) = true)
    (perms : SboxWorkspacePermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (sboxOperationEvents s (.multiply slot)) (runSboxOperation s (.multiply slot)) ∧
      (sboxOperationEvents s (.multiply slot)).length ≤ 321 := by
  let ready := execute multiplyPrep s
  simp only [checkSboxOperation, Bool.and_eq_true] at checked
  obtain ⟨start, sites⟩ := checked
  obtain ⟨site, _, shape⟩ := List.any_eq_true.mp sites
  obtain ⟨offset, coeffOffset⟩ := of_decide_eq_true shape
  obtain ⟨_, count, _, sp, _, active, cursor⟩ := multiply_prep_effect s live
  have next : ready.rip = sboxPC base (sboxMultiplyOffset site) := by
    rw [show ready.rip = _ from cursor, pc, sbox_pc_plus, offset]
  have destination : X86.canonical ready.rip = true := by rw [show ready.rip = _ from cursor]; exact canonical
  have prepared := fragment_observed start (pc.trans (sbox_at base _)) code entry (prepare_data a s) active
  have input (n : Nat) (inside : n + 8 ≤ 64) : DataPermitted a ⟨false, ready.regs.get .rsp + BitVec.ofNat 64 n, 8⟩ := by
    rw [sp]; exact perms.read n (by omega)
  have coef (i : Fin 8) : DataPermitted a
      ⟨false, ready.regs.get .rsp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 (multiplyDisplacements.get site), 8⟩ := by
    rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    have offsetBound : ∀ j : Fin 4, multiplyDisplacements.get j ≤ 256 := by decide +kernel
    exact perms.read _ (by have := i.isLt; have := offsetBound site; omega)
  obtain ⟨multiplied, tailSize⟩ := multiplication_native_observed base a ready site 8 (by decide) next (fun _ => count)
    active destination input coef (prepared.keeps_code entry code) entry
  have path := prepared.append multiplied
  rw [coeffOffset] at path tailSize
  refine ⟨path, ?_⟩
  simp only [sboxOperationEvents, List.length_append, observations_length]
  change multiplyPrep.length + (multiplicationEvents ready (workspaceOffset slot) 8).length ≤ _
  rw [tailSize]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem sbox_operation_native (base : Val) (a : Authority) (s : Cpu) (off : Nat) (op : SboxOperation)
    (live : s.ms = none) (pc : s.rip = sboxPC base off) (canonical : X86.canonical (s.rip + 29#64) = true)
    (checked : checkSboxOperation off op = true) (perms : SboxWorkspacePermissions a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (sboxOperationEvents s op) (runSboxOperation s op) ∧
      (sboxOperationEvents s op).length ≤ 321 := by
  cases op with
  | square =>
    have granted := data_grants_of_window a s squareCode .rsp 320 false (by decide +kernel) (by decide +kernel) perms.read
    have running := (square_effect s live).2.2.2.1
    have run := fragment_observed (show checkFragment .sbox off squareCode = true from checked)
      (pc.trans (sbox_at base _)) code entry granted running
    exact ⟨run, by simp only [sboxOperationEvents, observations_length]; decide +kernel⟩
  | store slot =>
    have granted := data_grants_of_window a s (storeScratchCode (workspaceOffset slot)) .rsp 320 true
      (by fin_cases slot <;> decide +kernel) (by fin_cases slot <;> decide +kernel) perms.write
    have running := (store_scratch_effect s (workspaceOffset slot) live).2.2.1
    have run := fragment_observed (show checkFragment .sbox off (storeScratchCode (workspaceOffset slot)) = true from checked)
      (pc.trans (sbox_at base _)) code entry granted running
    exact ⟨run, by simp only [sboxOperationEvents, observations_length]; fin_cases slot <;> decide +kernel⟩
  | multiply slot => exact sbox_multiply_operation_native base a s off slot live pc canonical checked perms code entry

attribute [local irreducible] runSboxOperation

set_option maxRecDepth 8192 in
private theorem sbox_operations_native (base : Val) (a : Authority) (s : Cpu) (off : Nat) (ops : List SboxOperation)
    (live : s.ms = none) (pc : s.rip = sboxPC base off) (canonical : canonicalSpan s.rip ((ops.map sboxSpan).sum + 29))
    (checked : checkSboxCore off ops = true) (perms : SboxWorkspacePermissions a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (sboxOperationsEvents s ops) (ops.foldl runSboxOperation s) ∧
      (sboxOperationsEvents s ops).length ≤ 321 * ops.length := by
  induction ops generalizing s off with
  | nil => exact ⟨.nil s, Nat.le_refl 0⟩
  | cons op tail ih =>
    let next := runSboxOperation s op
    simp only [checkSboxCore, Bool.and_eq_true] at checked
    obtain ⟨check, rest⟩ := checked
    have safe := canonical 29 (by omega)
    obtain ⟨front, headSize⟩ := sbox_operation_native base a s off op live pc safe check perms code entry
    obtain ⟨_, props, cursor⟩ := sbox_operation_effect s op live safe
    have nextPC : next.rip = sboxPC base (off + sboxSpan op) := by
      rw [show next.rip = _ from cursor, pc, sbox_pc_plus]
    have nextSpan : canonicalSpan next.rip ((tail.map sboxSpan).sum + 29) := by
      intro n inside
      rw [show next.rip = _ from cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canonical
      simp only [List.map_cons, List.sum_cons]
      omega
    have rights : SboxWorkspacePermissions a next := by
      constructor <;> intro n inside <;> rw [props.stack]
      · exact perms.read n inside
      · exact perms.write n inside
    obtain ⟨ran, tailSize⟩ := ih next (off + sboxSpan op) props.running nextPC nextSpan rest rights
      (front.keeps_code entry code)
    refine ⟨front.append ran, ?_⟩
    rw [sboxOperationsEvents, List.length_append, List.length_cons, Nat.mul_succ]
    change (sboxOperationEvents s op).length + (sboxOperationsEvents next tail).length ≤ _
    omega

theorem sbox_core_native_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = sboxPC base 0x7d) (canonical : canonicalSpan s.rip ((sboxOperations.map sboxSpan).sum + 29))
    (perms : SboxWorkspacePermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (sboxCoreEvents s) (executeSboxCore s) ∧ (sboxCoreEvents s).length ≤ 321 * sboxOperations.length :=
  sbox_operations_native base a s 0x7d sboxOperations live pc canonical sbox_core_fragments_checked perms code entry

theorem sbox_core_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = sboxPC base 0x7d) (canonical : canonicalSpan s.rip ((sboxOperations.map sboxSpan).sum + 29))
    (perms : SboxWorkspacePermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeSboxCore s) ∧ events.length ≤ 321 * sboxOperations.length :=
  ⟨_, sbox_core_native_observed base a s live pc canonical perms code entry⟩

set_option maxRecDepth 8192 in
private theorem sbox_operation_public (op : SboxOperation) (member : op ∈ sboxOperations)
    {s t : Cpu} (same : PublicRegisters [.rsp, .rdi] s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (canonical : X86.canonical (s.rip + 29#64) = true) :
    sboxOperationEvents s op = sboxOperationEvents t op ∧
      PublicRegisters [.rsp, .rdi] (runSboxOperation s op) (runSboxOperation t op) := by
  have canonicalT : X86.canonical (t.rip + 29#64) = true := by rw [← same.pc]; exact canonical
  obtain ⟨_, outS, pcS⟩ := sbox_operation_effect s op liveS canonical
  obtain ⟨_, outT, pcT⟩ := sbox_operation_effect t op liveT canonicalT
  have final : PublicRegisters [.rsp, .rdi] (runSboxOperation s op) (runSboxOperation t op) := by
    refine ⟨by rw [pcS, pcT, same.pc], ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [outS.stack, outT.stack]; exact same.values .rsp (by simp)
    · rw [outS.output, outT.output]; exact same.values .rdi (by simp)
  refine ⟨?_, final⟩
  cases op with
  | square =>
    exact (public_fragment same (ops := squareCode) (by decide +kernel) (by simpa only [runSboxOperation] using outS.running) (by simpa only [runSboxOperation] using outT.running)).1
  | store slot =>
    exact (public_fragment same (ops := storeScratchCode (workspaceOffset slot)) (by fin_cases slot <;> decide +kernel)
      (by simpa only [runSboxOperation] using outS.running) (by simpa only [runSboxOperation] using outT.running)).1
  | multiply slot =>
    obtain ⟨_, countS, _, spS, _, runningS, startS⟩ := multiply_prep_effect s liveS
    obtain ⟨_, countT, _, spT, _, runningT, startT⟩ := multiply_prep_effect t liveT
    have ready : PublicRegisters [.rsp, .rcx] (execute multiplyPrep s) (execute multiplyPrep t) := by
      refine ⟨by rw [startS, startT, same.pc], ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [spS, spT]; exact same.values .rsp (by simp)
      · exact countS.trans countT.symm
    have site : ∃ i : Fin 4, multiplyDisplacements.get i = workspaceOffset slot := by
      fin_cases slot
      · simp [sboxOperations] at member
      all_goals decide +kernel
    obtain ⟨site, disp⟩ := site
    have latch : X86.canonical (execute multiplyPrep s).rip = true := by rw [startS]; exact canonical
    have body := multiplication_public_trace site 8 (by decide) ready (fun _ => countS) runningS runningT latch
    rw [disp] at body
    exact congrArg₂ List.append (public_fragment (ops := multiplyPrep) same (by decide +kernel) runningS runningT).1 body

set_option maxRecDepth 8192 in
private theorem sbox_operations_public (ops : List SboxOperation) (subset : ops ⊆ sboxOperations)
    {s t : Cpu} (same : PublicRegisters [.rsp, .rdi] s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (canonical : canonicalSpan s.rip ((ops.map sboxSpan).sum + 29)) :
    sboxOperationsEvents s ops = sboxOperationsEvents t ops ∧
      PublicRegisters [.rsp, .rdi] (ops.foldl runSboxOperation s) (ops.foldl runSboxOperation t) := by
  induction ops generalizing s t with
  | nil => exact ⟨rfl, same⟩
  | cons op tail ih =>
    have safe := canonical 29 (by omega)
    have safeT : X86.canonical (t.rip + 29#64) = true := by rw [← same.pc]; exact safe
    obtain ⟨observation, ready⟩ := sbox_operation_public op (subset List.mem_cons_self) same liveS liveT safe
    obtain ⟨_, left, nextPC⟩ := sbox_operation_effect s op liveS safe
    have right := (sbox_operation_effect t op liveT safeT).2.1.running
    have nextSpan : canonicalSpan (runSboxOperation s op).rip ((tail.map sboxSpan).sum + 29) := by
      intro n inside
      rw [nextPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply canonical
      simp only [List.map_cons, List.sum_cons]
      omega
    obtain ⟨tailTrace, returned⟩ := ih (fun _ member => subset (List.mem_cons_of_mem _ member)) ready left.running right nextSpan
    exact ⟨congrArg₂ List.append observation tailTrace, returned⟩

theorem sbox_core_public_trace {s t : Cpu} (same : PublicRegisters [.rsp, .rdi] s t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (canonical : canonicalSpan s.rip ((sboxOperations.map sboxSpan).sum + 29)) :
    sboxCoreEvents s = sboxCoreEvents t ∧ PublicRegisters [.rsp, .rdi] (executeSboxCore s) (executeSboxCore t) :=
  sbox_operations_public _ (fun _ member => member) same liveS liveT canonical

end Crypto.AES128CTR.X86_64
