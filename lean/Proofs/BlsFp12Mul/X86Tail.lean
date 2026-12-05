import Proofs.BlsFp12Mul.X86Context
import Proofs.BlsFp12Mul.Copy

namespace Crypto.BlsFp12Mul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 savedReg Event)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.HMACSHA256.X86_64
  (returnCode restoredState restored_stack_and_link restored_register restored_live savedBase
    savedOffset frame_saved_word pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (caller_leave_execution execute_append)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord copy_prefix)
open Crypto.BlsFp12Conjugate (slice_inside copied_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, X86.canonical (src s + BitVec.ofNat 64 i) = true ∧ a.readable (src s + BitVec.ofNat 64 i))
    (write : ∀ i < 8, X86.canonical (dst s + BitVec.ofNat 64 i) = true ∧ a.writable (dst s + BitVec.ofNat 64 i)) :
    DataGrants a copyWord s := by
  simp only [copyWord, DataGrants]
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, src]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, dst, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within


def atCopy (s : Cpu) := execute copyArgs s
def copied (s : Cpu) := execute copy (atCopy s)
def completed (s : Cpu) := execute (returnCode 1160#64 7) (copied s)

structure CopyReady (start s : Cpu) : Prop where
  source : src (atCopy s) = workAt (layout start) 2
  target : dst (atCopy s) = (layout start).result + 288#64
  stack : (atCopy s).regs.get .rsp = s.regs.get .rsp
  memory : (atCopy s).mem = s.mem
  alive : (atCopy s).ms = none
  pc : (atCopy s).rip = s.rip + 15#64

theorem copy_ready {start s : Cpu} (p : Pointers start s) (live : s.ms = none) :
    CopyReady start s := by
  have effect : atCopy s =
      { s with
        regs := (s.regs.set .rcx (s.regs.get .rsp + 576#64)).set .rdx (s.regs.get .rbx + 288#64)
        rip := s.rip + 15#64 } := by
    unfold atCopy copyArgs address
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [Crypto.BlsFp2Neg.X86_64.lea_reg _ _ _ _ _ live]
    rw [Crypto.BlsFp2Neg.X86_64.lea_reg _ .rdx .rbx _ _ (by exact live)]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect, src, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, p.work]; rfl
  · rw [effect, dst, Regs.get_set_same]; exact congrArg (· + 288#64) p.output
  · rw [effect, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [effect]
  · rw [effect]; exact live
  · rw [effect]

open Crypto.BlsFp6Neg (fullRegion)

theorem high_valid {base : Val} (c : Invocation base) :
    (fullRegion ((layout c.cpu).result + 288#64)).Valid := coefficient_valid c.outputValid 1

theorem high_inside {base : Val} (c : Invocation base) (p : Val) :
    (fullRegion ((layout c.cpu).result + 288#64)).Contains p →
      (whole (layout c.cpu).result).Contains p := coefficient_inside c.outputValid 1 p

theorem copy_separate {base : Val} (c : Invocation base) :
    (fullRegion ((layout c.cpu).result + 288#64)).Disjoint (fullRegion (workAt (layout c.cpu) 2)) :=
  fun p h => (valid_layout c).workOut p
    ⟨Crypto.BlsFp12Mul.work_inside (valid_layout c) 2 p h.2, high_inside c p h.1⟩

theorem copy_source_inside {base : Val} (c : Invocation base) (p : Val)
    (h : (BlsFp12Conjugate.copiedRegion (workAt (layout c.cpu) 2) 36).Contains p) :
    (stack c.cpu).Contains p :=
  work_inside c p (slice_inside (workArea (layout c.cpu)) 576 288 (valid_layout c).work
    (by change 576+288 ≤ 1152; decide) (by decide) p h)

theorem copy_grants {base : Val} (c : Invocation base) {s : Cpu} (ready : CopyReady c.cpu s)
    (n : Nat) (fits : n ≤ 36) : DataGrants c.authority (List.replicate n copyWord).flatten (atCopy s) := by
  let p := atCopy s
  have dvalid := ready.target.symm ▸ high_valid c
  have svalid := ready.source.symm ▸ work_valid (valid_layout c) 2
  have apart : (BlsFp12Conjugate.copiedRegion (dst p) 36).Disjoint (BlsFp12Conjugate.copiedRegion (src p) 36) := by
    rw [ready.target, ready.source]
    exact copy_separate c
  induction n with
  | zero => trivial
  | succ n ih =>
    have effects := copy_prefix p ready.alive dvalid svalid (.inr apart) n (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, data_grants_append]
    refine ⟨ih (by omega), word_grants _ c.authority effects.live ?_ ?_⟩
    · intro j hi
      rw [effects.source, ready.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.readStack _ (copy_source_inside c _
        (caller_region_contains_offset _ (work_valid (valid_layout c) 2) _ (by change _ < 288; omega)))
    · intro j hi
      rw [effects.target, ready.target, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.writeOutput _ (high_inside c _ (caller_region_contains_offset _ (high_valid c) _ (by change _ < 288; omega)))

structure CopyEffects (start s : Cpu) : Prop where
  memory : byteView (copied s).mem = commit (layout start) (byteView s.mem)
  savedSp : (copied s).regs.get .rsp = (layout start).work
  pc : (copied s).rip = s.rip + 519#64
  alive : (copied s).ms = none

theorem own_copy_effect {base : Val} (c : Invocation base) {s : Cpu} (p : Pointers c.cpu s)
    (live : s.ms = none) : CopyEffects c.cpu s := by
  have ready := copy_ready p live
  have apart : (BlsFp12Conjugate.copiedRegion (dst (atCopy s)) 36).Disjoint
      (BlsFp12Conjugate.copiedRegion (src (atCopy s)) 36) := by
    rw [ready.target, ready.source]
    exact copy_separate c
  have copiedPrefix := copy_prefix _ ready.alive (ready.target.symm ▸ high_valid c)
    (ready.source.symm ▸ work_valid (valid_layout c) 2) (.inr apart) 36 (by decide)
  have mem := copiedPrefix.memory
  rw [ready.target, ready.source, ready.memory] at mem
  refine ⟨mem, copiedPrefix.stack.trans (ready.stack.trans p.work), ?_, copiedPrefix.live⟩
  change (execute (List.replicate 36 copyWord).flatten (atCopy s)).rip = _
  rw [copiedPrefix.pc, ready.pc, BitVec.add_assoc]
  rfl

structure Completed (start body out : Cpu) : Prop where
  committed : byteView out.mem = commit (layout start) (byteView body.mem)
  ret : out.rip = start.mem.readSize .q (start.regs.get .rsp)
  stack : out.regs.get .rsp = start.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ k : Fin 6, out.regs.get (savedReg k) = start.regs.get (savedReg k)
  returnWord : (copied body).mem.readSize .q ((copied body).regs.get .rsp + 1160#64 + 48#64) =
    start.mem.readSize .q (start.regs.get .rsp)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem finish {base : Val} (c : Invocation base) {s : Cpu}
    (ptr : Pointers c.cpu s) (live : s.ms = none)
    (saved : ∀ p, (parentSpill c.cpu).Contains p → (byteView s.mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p)
    (linkHeld : ∀ p, (link c.cpu).Contains p → (byteView s.mem).cells p = (byteView c.cpu.mem).cells p) :
    Completed c.cpu s (completed s) := by
  have copyFacts := own_copy_effect c ptr live
  have epSp : ((copied s).regs.get .rsp + 1160#64) = savedBase c.cpu := by
    rw [copyFacts.savedSp]
    change c.cpu.regs.get .rsp - 1208#64 + 1160#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  have retAddr : savedBase c.cpu + 48#64 = (link c.cpu).base := by
    change c.cpu.regs.get .rsp - 48#64 + 48#64 = c.cpu.regs.get .rsp
    exact BitVec.sub_add_cancel _ _
  have returnWord : (copied s).mem.readSize .q ((copied s).regs.get .rsp + 1160#64 + 48#64) =
      c.cpu.mem.readSize .q (link c.cpu).base := by
    rw [epSp, retAddr, byteView_read64, byteView_read64, copyFacts.memory]
    apply read64_eq_of_cells
    intro i
    have hit := caller_region_contains_offset _ c.linkValid i.val i.isLt
    exact (copied_outside _ _ _ 36 (high_valid c) _ (fun h => c.outputLink _ ⟨high_inside c _ h, hit⟩)).trans
      (linkHeld _ hit)
  have canonical : X86.canonical ((copied s).mem.readSize .q ((copied s).regs.get .rsp + 1160#64 + 48#64)) = true := by
    rw [returnWord]
    exact c.returnCanonical
  have exit : completed s = restoredState (copied s) 1160#64 7 :=
    caller_leave_execution _ _ _ copyFacts.alive canonical
  obtain ⟨sp, ip, mem⟩ := restored_stack_and_link (copied s) 1160#64 7
  refine ⟨?_, ?_, ?_, ?_, ?_, returnWord⟩
  · rw [exit, mem]; exact copyFacts.memory
  · rw [exit, ip]; exact returnWord
  · rw [exit, sp, epSp]
    change c.cpu.regs.get .rsp - 48#64 + 56#64 = _
    bv_omega
  · rw [exit, restored_live]; exact copyFacts.alive
  · intro k
    rw [exit, restored_register, epSp]
    have slot : 8 * (5 - k.val) = savedOffset k := rfl
    rw [slot]
    have same : (copied s).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) =
        (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) := by
      rw [byteView_read64, byteView_read64, copyFacts.memory]
      apply read64_eq_of_cells
      intro j
      rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      have bound : savedOffset k + j.val < 48 := by
        rw [← slot]
        have := k.isLt
        have := j.isLt
        omega
      have held := caller_region_contains_offset _ (parent_valid c) _ bound
      exact (copied_outside _ _ _ 36 (high_valid c) _ (fun h => c.stackOutput _ ⟨inside_parent c held, high_inside c _ h⟩)).trans
        (saved _ held)
    rw [same, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu k

end Crypto.BlsFp12Mul.X86_64
