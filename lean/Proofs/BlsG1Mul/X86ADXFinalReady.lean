import Proofs.BlsG1Mul.X86ADXFinalInvocation
import Proofs.BlsG1Mul.X86ChildMemory

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX.AddChild
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.BlsG1Add.Standard.X86_64.ADX (poolRegion oneRegion point_agrees)
open Crypto.BlsG1Mul.Standard.X86_64 (Workspace callSlot childWorkspace workspace_regions_valid workspace_regions_inside
  workspace_regions_disjoint link_write_frame loaded_from_cells pool_words_from_cells pool_inverse_from_cells
  canonical_point_coordinates)
open EthLib.Cryptography.Bls (G1 Fp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 700000

theorem final_call_frame (base : Val) (s : Cpu) (live : s.ms = none)
    (valid : (childWorkspace (s.regs.get .rsp)).Valid) (p : Val)
    (away : ¬(callSlot (s.regs.get .rsp)).Contains p) :
    (byteView (finalEntry base s).mem).cells p = (byteView s.mem).cells p := by
  have args := final_arguments_effect s live
  simp only [finalEntry,called,args.memory,args.stack]
  exact link_write_frame (workspace_regions_valid _ valid).2.2.1 p away

theorem final_ready (base : Val) (outer : Authority) (s : Cpu) (live : s.ms = none) (p q : G1 Fp)
    (work : Workspace outer (s.regs.get .rsp)) (image : ImageResources base outer s) (output : FinalOutput base outer s)
    (pool : PoolResources base outer s s) (returnPC : canonical (base+687#64) = true)
    (left : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates p)
    (right : pointValue (byteView s.mem) (s.regs.get .rsp+144#64) = coordinates q) :
    ∃ c : Crypto.BlsG1Add.Standard.X86_64.ADX.Invocation (addBase base),
      c.cpu = finalEntry base s ∧ Crypto.BlsFp6Mul.X86_64.Subset c.authority outer ∧
      pointValue (byteView c.cpu.mem) (layout c.cpu).first = coordinates p ∧
      pointValue (byteView c.cpu.mem) (layout c.cpu).second = coordinates q := by
  let t := finalEntry base s
  have slotInside := (workspace_regions_inside (s.regs.get .rsp) work.valid).2.2.1
  have code : ∀ r : ChildImage, Crypto.X86_64.FieldReplay.loaded r.bytes (r.address (addBase base)) t := by
    intro r
    exact loaded_from_cells (image.loaded r) (image.extent r)
      (fun addr hit => final_call_frame base s live work.valid addr (fun slot => image.outside r addr hit (slotInside addr slot)))
  have poolFrame (op : Crypto.BlsG1Double.Operation) (addr : Val)
      (inPool : (poolRegion (addBase base) op).Contains addr) :
      (byteView t.mem).cells addr = (byteView s.mem).cells addr :=
    final_call_frame base s live work.valid addr (fun slot => pool.outside op addr inPool (slotInside addr slot))
  have oneFrame (addr : Val) (inPool : (oneRegion (addBase base)).Contains addr) :
      (byteView t.mem).cells addr = (byteView s.mem).cells addr :=
    final_call_frame base s live work.valid addr (fun slot => pool.oneOutside addr inPool (slotInside addr slot))
  have one := pool_words_from_cells pool.oneValid (by exact (by decide : 48 ≤ 48)) oneFrame
  have pool' : PoolResources base outer s t :=
    ⟨pool.valid, pool.outside, pool.read,
     fun op => (pool_words_from_cells (pool.valid op)
       (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (poolFrame op)).trans (pool.modulus op),
     (pool_inverse_from_cells (pool.valid .mul) rfl (poolFrame .mul)).trans pool.inverse,
     pool.oneValid,pool.oneOutside,pool.oneRead,(congrArg Crypto.BlsFpNeg.Words.value one).trans pool.one⟩
  obtain ⟨_,_,leftEq,rightEq,_⟩ := final_layouts base s live
  obtain ⟨_,_,_,_,_,_,_,slotLeft,slotRight,_,_,_,_⟩ := workspace_regions_disjoint (s.regs.get .rsp) work.valid
  have rawLeft : pointValue (byteView t.mem) (layout t).first = coordinates p := by
    rw [leftEq]
    refine (point_agrees _ _ _ (workspace_regions_valid _ work.valid).2.2.2.1 ?_).trans left
    exact fun a h => final_call_frame base s live work.valid a (fun slot => slotLeft a ⟨slot,h⟩)
  have rawRight : pointValue (byteView t.mem) (layout t).second = coordinates q := by
    rw [rightEq]
    refine (point_agrees _ _ _ (workspace_regions_valid _ work.valid).2.2.2.2.1 ?_).trans right
    exact fun a h => final_call_frame base s live work.valid a (fun slot => slotRight a ⟨slot,h⟩)
  have values : ∀ second i, inputValue (layout t) (byteView t.mem) second i < Crypto.BlsFpNeg.modulus := by
    intro second i
    let dl : Crypto.BlsG1Double.Layout := ⟨source (layout t) second,0#64,0#64,⟨0#64,0⟩⟩
    change Crypto.BlsG1Double.inputValue dl (byteView t.mem) i < Crypto.BlsFpNeg.modulus
    cases second
    · exact canonical_point_coordinates (l := dl) rawLeft i
    · exact canonical_point_coordinates (l := dl) rawRight i
  obtain ⟨c,eq,held⟩ := final_invocation base outer s live work image output code pool' returnPC values
  refine ⟨c,eq,held,?_⟩
  rw [eq]
  exact ⟨rawLeft,rawRight⟩

#print axioms final_ready
end Crypto.BlsG1Mul.Standard.X86_64.ADX.AddChild
