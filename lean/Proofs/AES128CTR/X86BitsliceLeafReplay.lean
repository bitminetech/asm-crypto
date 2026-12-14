import Proofs.AES128CTR.X86BitsliceCoreReplay
import Proofs.AES128CTR.X86BitsliceLeaf
import Proofs.Poly1305.X86BlocksFrameAccess
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted dataEvents pushData popData push_observations data_grants_of_events readWord writeWord)
open Crypto.HMACSHA256.X86_64 (popInstruction restoreSlot pop_step)

set_option maxRecDepth 8192 in
theorem bitslice_leaf_fragments_checked :
    checkFragment .bitslice 0 leafEnterCode = true ∧ checkFragment .bitslice 0x56d leafLeaveCode = true := by
  decide +kernel

structure BitslicePermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  literals : TransposePermissions base a
  bitReadOnly : ∀ ph : Fin 3, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩ p → ¬a.writable p
  byteReadOnly : ∀ i : Fin 12, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩ p → ¬a.writable p
  stackWrite : ∀ i : Fin 4, DataPermitted a ⟨true, leafStack s + BitVec.ofNat 64 (8 * i.val), 8⟩
  stackRead : ∀ i : Fin 5, DataPermitted a ⟨false, leafStack s + BitVec.ofNat 64 (8 * i.val), 8⟩
  input : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rdi) i, 8⟩
  direction : DataPermitted a ⟨false, s.regs.get .rsi, 8⟩
  output : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩

theorem leaf_push_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (grant : ∀ i : Fin 4, DataPermitted a ⟨true, leafStack s + BitVec.ofNat 64 (8 * i.val), 8⟩) :
    DataGrants a leafEnterCode s := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events (push_observations leafSaveSlots s live)
  intro obs found
  have positions : pushData leafSaveSlots (s.regs.get .rsp) =
      ([3, 2, 1, 0] : List (Fin 4)).map (fun i => writeWord (leafStack s + BitVec.ofNat 64 (8 * i.val))) := by
    simp [pushData, leafSaveSlots, leafStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [positions] at found
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp found
  exact grant i

private theorem pop_observations (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (kept : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    dataEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = some (popData slots (s.regs.get .rsp)) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    have first : Crypto.Poly1305.X86_64.localAccesses s (popInstruction slot) =
        some [readWord (s.regs.get .rsp)] := rfl
    have stack : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ (kept slot List.mem_cons_self), Regs.get_set_same]
    simp only [List.map_cons, List.cons_append, dataEvents, first, Option.bind_some, pop_step s slot live]
    rw [ih (restoreSlot s slot) (show (restoreSlot s slot).ms = none from live)
      (fun a hit => kept a (List.mem_cons_of_mem _ hit)), stack]
    rfl

theorem leaf_pop_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (perms : ∀ i : Fin 5, DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val), 8⟩) :
    DataGrants a leafLeaveCode s := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events (pop_observations leafSaveSlots.reverse s live (by decide +kernel))
  intro obs found
  have positions : popData leafSaveSlots.reverse (s.regs.get .rsp) =
      (List.finRange 5).map (fun i => readWord (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) := by
    simp [popData, leafSaveSlots, List.finRange_succ, BitVec.add_assoc]
  rw [positions] at found
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp found
  exact perms i

def bitsliceEvents (s : Cpu) : List Crypto.X86_64.Event :=
  let opened := execute leafEnterCode s
  (observations leafEnterCode s ++ bitsliceCoreEvents opened) ++ observations leafLeaveCode (executeBitsliceCore opened)

attribute [local irreducible] executeBitsliceCore

set_option maxRecDepth 8192 in
theorem bitslice_native_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = bitslicePC base 0) (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem)
    (apart : BitsliceLeafSeparation s) (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (perms : BitslicePermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (bitsliceEvents s) (executeBitslice s) ∧ (bitsliceEvents s).length ≤ 367 := by
  let opened := execute leafEnterCode s
  let ready := executeBitsliceCore opened
  have frame := bitslice_leaf_enter s live
  have active : opened.ms = none := (congrArg Cpu.ms frame).trans live
  have began := fragment_observed bitslice_leaf_fragments_checked.1 (pc.trans (bitslice_at base _))
    code entry (leaf_push_data a s live perms.stackWrite) active
  have next : opened.rip = bitslicePC base 8 := by
    rw [show opened.rip = _ from congrArg Cpu.rip frame, pc, bitslicePC, BitVec.add_assoc]
    rfl
  have ptr : opened.regs.get .rdi = s.regs.get .rdi := by
    rw [show opened = _ from frame]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)
  have stack : opened.regs.get .rsp = leafStack s := by
    rw [show opened = _ from frame, Regs.get_set_same]
  have masks : BitsliceLiterals base opened.mem := by
    have parts (i : Fin 3) : opened.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset i)) = swapMask i := by
      apply (Mem.readN_congr _ _ _ 8 ?_).trans (literals.bits i)
      intro j hj
      exact began.keeps_unwritable _ (perms.bitReadOnly i _ ⟨j, hj, rfl⟩)
    have bytes (i : Fin 12) : opened.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask := by
      apply (Mem.readN_congr _ _ _ 8 ?_).trans (literals.bytes i)
      intro j hj
      exact began.keeps_unwritable _ (perms.byteReadOnly i _ ⟨j, hj, rfl⟩)
    exact ⟨parts, bytes⟩
  have direction : opened.regs.get .rsi = s.regs.get .rsi := by
    rw [show opened = _ from frame]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)
  obtain ⟨packed, bodySize⟩ := bitslice_core_observed base a opened active next branches masks perms.literals
    (fun i => by rw [ptr]; exact perms.input i) (by rw [direction]; exact perms.direction) (fun i => by rw [ptr]; exact perms.output i) (began.keeps_code entry code) entry
  have through := began.append packed
  obtain ⟨_, kept, cursor, running, _⟩ := bitslice_core_effect opened base active next branches masks
  have savedStack : ready.regs.get .rsp = leafStack s := (kept _ (by decide) (by decide) (by decide +kernel)).trans stack
  have rights := leaf_pop_data a ready running (fun i => by rw [savedStack]; exact perms.stackRead i)
  have returnLive := (bitslice_leaf_effect s base live (by simpa only [bitslicePC, Nat.add_zero] using pc)
    branches literals apart target).2.2.2.2.2.2.2.1
  have done := fragment_observed bitslice_leaf_fragments_checked.2
    ((show ready.rip = bitslicePC base 0x56d from cursor).trans (bitslice_at base _)) (through.keeps_code entry code) entry rights
    (show (execute leafLeaveCode ready).ms = none from returnLive)
  have final : CtrNativeRun base a ready (observations leafLeaveCode ready) (executeBitslice s) := done
  refine ⟨through.append final, ?_⟩
  simp only [bitsliceEvents, List.length_append, observations_length, show leafEnterCode.length = 4 by rfl,
    show leafLeaveCode.length = 5 by rfl]
  change 4 + (bitsliceCoreEvents opened).length + 5 ≤ _
  omega

theorem bitslice_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = bitslicePC base 0) (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem)
    (apart : BitsliceLeafSeparation s) (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (perms : BitslicePermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeBitslice s) ∧ events.length ≤ 367 :=
  ⟨_, bitslice_native_observed base a s live pc branches literals apart target perms code entry⟩

set_option maxRecDepth 8192 in
theorem bitslice_leaf_public_trace (base : Val) {s t : Cpu} (same : PublicRegisters bitslicePublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = bitslicePC base 0) (branches : BitsliceBranches base)
    (literalsS : BitsliceLiterals base (execute leafEnterCode s).mem)
    (literalsT : BitsliceLiterals base (execute leafEnterCode t).mem)
    (direction : (execute leafEnterCode s).mem.readSize .q ((execute leafEnterCode s).regs.get .rsi) =
      (execute leafEnterCode t).mem.readSize .q ((execute leafEnterCode t).regs.get .rsi)) :
    bitsliceEvents s = bitsliceEvents t := by
  let openedS := execute leafEnterCode s
  let openedT := execute leafEnterCode t
  let outS := executeBitsliceCore openedS
  let outT := executeBitsliceCore openedT
  have savedS := bitslice_leaf_enter s liveS
  have savedT := bitslice_leaf_enter t liveT
  have stack := same.values .rsp (by simp [bitslicePublicRegisters])
  have entry := push_public leafSaveSlots same.pc stack liveS liveT
  have startS : openedS.rip = bitslicePC base 8 := by
    rw [congrArg Cpu.rip savedS, pc, bitslicePC, BitVec.add_assoc]
    rfl
  have sameOpened : PublicRegisters bitslicePublicRegisters openedS openedT := by
    refine ⟨?_, ?_⟩
    · rw [congrArg Cpu.rip savedS, congrArg Cpu.rip savedT, same.pc]
    · intro r member
      have values := same.values r member
      simp only [bitslicePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · rw [show openedS = _ from savedS, show openedT = _ from savedT, Regs.get_set_same, Regs.get_set_same,
          leafStack, leafStack, stack]
      · rw [show openedS = _ from savedS, show openedT = _ from savedT,
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
        exact values
      · rw [show openedS = _ from savedS, show openedT = _ from savedT,
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
        exact values
  have runningS : openedS.ms = none := (congrArg Cpu.ms savedS).trans liveS
  have runningT : openedT.ms = none := (congrArg Cpu.ms savedT).trans liveT
  have body := bitslice_core_public_trace base sameOpened runningS runningT startS branches literalsS literalsT direction
  obtain ⟨_, keepS, exitS, validS, _⟩ := bitslice_core_effect openedS base runningS startS branches literalsS
  obtain ⟨_, keepT, exitT, validT, _⟩ := bitslice_core_effect openedT base runningT (sameOpened.pc.symm.trans startS) branches literalsT
  have sp : outS.regs.get .rsp = outT.regs.get .rsp := by
    rw [keepS _ (by decide) (by decide) (by decide +kernel), keepT _ (by decide) (by decide) (by decide +kernel)]
    exact sameOpened.values .rsp (by simp [bitslicePublicRegisters])
  have finish := pop_public leafSaveSlots.reverse (by decide +kernel) (exitS.trans exitT.symm) sp validS validT
  exact congrArg₂ List.append (congrArg₂ List.append entry body) finish

end Crypto.AES128CTR.X86_64
