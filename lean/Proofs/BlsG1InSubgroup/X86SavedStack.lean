import Proofs.BlsG1InSubgroup.X86Front
import Proofs.BlsG1InSubgroup.X86FieldEffect
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_word frame_saved_memory)
open Crypto.ARM64.Imported (write64_cells_outside caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slices_disjoint)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarResult callerOwned pointOutput)
open EthLib.Cryptography.Bls (G1 Fp)

set_option maxRecDepth 16000

def saveArea (initial : Cpu) : Region := slice (fullStack initial) 2232 48

def SavedRegisters (initial observed : Cpu) : Prop :=
  ∀ p, (saveArea initial).Contains p → (byteView observed.mem).cells p = (byteView (frontCapture initial).mem).cells p

theorem SavedRegisters.after {initial s t : Cpu} (known : SavedRegisters initial s)
    (effect : ∀ p, (saveArea initial).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    SavedRegisters initial t :=
  fun p h => (effect p h).trans (known p h)

theorem SavedRegisters.same_memory {initial s t : Cpu} (known : SavedRegisters initial s) (effect : t.mem = s.mem) :
    SavedRegisters initial t :=
  known.after (fun p _ => congrArg (fun m => (byteView m).cells p) effect)

theorem front_saves {adx : Bool} {base : Val} (c : Invocation adx base) : SavedRegisters c.cpu (frontState c.cpu) := by
  have cap := capture_effect c.cpu c.live
  have probe : ProbeEffect .inputZ (frontCapture c.cpu) (frontProbe c.cpu) := Probe.inputZ.effect _ cap.live
  have memory : (frontState c.cpu).mem = (frontCapture c.cpu).mem :=
    (input_marker_frame _ probe.live).1.trans probe.memory
  exact (show SavedRegisters c.cpu (frontCapture c.cpu) from fun _ _ => rfl).same_memory memory

theorem saved_word {adx : Bool} {base : Val} (c : Invocation adx base) {s : Cpu}
    (saved : SavedRegisters c.cpu s) (i : Fin 6) :
    s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  have slot : (slice (fullStack c.cpu) 2232 48).base = savedBase c.cpu := by
    simp only [saveArea,fullStack,slice,savedBase]
    bv_omega
  have same := read_word_of_frame (before := (frontCapture c.cpu).mem) (after := s.mem)
    (slice_valid _ _ _ c.stackValid (by change 2232+48 ≤ 2288; decide) (by decide))
    saved (savedOffset i) (by change 8 * (5 - i.val) + 8 ≤ 48; have := i.isLt; omega)
  rw [slot] at same
  have written := frame_saved_word .entry c.cpu i
  rw [frame_saved_memory] at written
  have capture : (frontCapture c.cpu).mem = pushedMemory c.cpu 6 := (capture_effect c.cpu c.live).memory
  rw [capture] at same
  exact same.trans written

theorem scalar_preserves_saves {adx again : Bool} {base : Val} {c : Invocation adx base}
    {s t : Cpu} {q : G1 Fp} (stage : AtScalar c again s)
    (result : ScalarResult (scalarEntry adx again s) t q) (prior : SavedRegisters c.cpu s) :
    SavedRegisters c.cpu t := by
  let child := scalarEntry adx again s
  have enter := scalar_entry adx again base s stage.live stage.pc c.scalar_pc
  have ⟨owned,_,link⟩ := scalar_stack (scalar_register_stack stage.stack enter)
  have dest := scalar_register_output stage.stack enter
  have childLinkValid : (nestedLink c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 1880+8 ≤ 2288; decide) (by decide)
  have linkApart : (nestedLink c.cpu).Disjoint (saveArea c.cpu) :=
    slices_disjoint _ _ _ _ _ c.stackValid (by decide : 1880+8 ≤ 2232) (by decide : 2232+48 ≤ 2288)
      (by decide) (by decide)
  have stackApart : (callerOwned child).Disjoint (saveArea c.cpu) := by
    rw [show callerOwned child = _ from owned]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide : 1880 ≤ 2232) (by decide : 2232+48 ≤ 2288)
      (by decide) (by decide)
  have outApart : (pointOutput child).Disjoint (saveArea c.cpu) := by
    change (Crypto.BlsG1Double.pointRegion (child.regs.get .rdx)).Disjoint _
    rw [show Crypto.BlsG1Double.pointRegion (child.regs.get .rdx) = _ from dest]
    cases again
    · exact slices_disjoint _ _ _ _ _ c.stackValid (by decide : 2032+144 ≤ 2232)
        (by decide : 2232+48 ≤ 2288) (by decide) (by decide)
    · exact slices_disjoint _ _ _ _ _ c.stackValid (by decide : 1888+144 ≤ 2232)
        (by decide : 2232+48 ≤ 2288) (by decide) (by decide)
  refine prior.after (fun p h => (result.frame p (fun inside => stackApart p ⟨inside,h⟩)
    (fun inside => outApart p ⟨inside,h⟩)).trans ?_)
  rw [enter.memory,byteView_write64,nested_link_base stage.stack]
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ childLinkValid p (fun hit => linkApart _ ⟨hit,h⟩))

#print axioms saved_word
#print axioms scalar_preserves_saves

theorem WrapperFieldEffect.saved_area {adx : Bool} {base : Val} {c : Invocation adx base}
    {site op} {s t : Cpu} (result : WrapperFieldEffect c site op s t) (stage : AtField c site s)
    (prior : SavedRegisters c.cpu s) : SavedRegisters c.cpu t := by
  have entered := field_entry adx site base s stage.live stage.pc (c.field_pc site)
  have placed := (field_stack stage.stack entered).1
  change fieldSpill (fieldEntry adx site s) = _ at placed
  have dst := field_output_slice (base := base) site stage.stack
  have same : slice (ownedStack c.cpu) (1888+outputOffset site) 48 =
      slice (fullStack c.cpu) (1888+outputOffset site) 48 := by
    simp only [ownedStack,slice,BitVec.add_zero]
  rw [same] at dst
  have stackApart : (slice (fullStack c.cpu) 1824 64).Disjoint (saveArea c.cpu) :=
    slices_disjoint _ _ _ _ _ c.stackValid (by decide : 1824+64 ≤ 2232) (by decide : 2232+48 ≤ 2288)
      (by decide) (by decide)
  have endBefore : ∀ i : Fin 10, 1888+outputOffset i+48 ≤ 2232 := by decide +kernel
  have resultApart : (slice (fullStack c.cpu) (1888+outputOffset site) 48).Disjoint (saveArea c.cpu) :=
    slices_disjoint _ _ _ _ _ c.stackValid (endBefore site) (by decide : 2232+48 ≤ 2288) (by decide) (by decide)
  exact prior.after (fun p h => result.frame p (fun inSpill => stackApart p ⟨placed ▸ inSpill,h⟩)
    (fun inResult => resultApart p ⟨dst ▸ inResult,h⟩))

#print axioms WrapperFieldEffect.saved_area

end Crypto.BlsG1InSubgroup.X86_64
