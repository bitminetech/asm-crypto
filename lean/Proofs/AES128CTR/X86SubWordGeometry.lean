import Proofs.AES128CTR.X86EncryptRoundGeometry
import Proofs.AES128CTR.X86LeafGeometry
import Proofs.AES128CTR.X86SubWordExecution

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def subwordStackRegion (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 360
def subwordDataRegion (s : Cpu) : Region := planeRegion (subWordBuffer s)

structure SubWordLayout (base : Val) (s : Cpu) : Prop where
  stack : (subwordStackRegion s).Valid
  data : (subwordDataRegion s).Valid
  literals : (literalRegion base).Valid
  stackData : (subwordStackRegion s).Disjoint (subwordDataRegion s)
  stackLiterals : (subwordStackRegion s).Disjoint (literalRegion base)
  dataLiterals : (subwordDataRegion s).Disjoint (literalRegion base)

private theorem subword_call_slice (s : Cpu) :
    regionSlice (subwordStackRegion s) 352 8 = ⟨encryptCallStack s, 8⟩ :=
  stackRegion_slice _ 360 352 8 (by decide)

private theorem subword_transpose_slice (s ready : Cpu) (sp : ready.regs.get .rsp = encryptCallStack s) :
    regionSlice (subwordStackRegion s) 320 40 = bitsliceFrameRegion ready := by
  rw [subwordStackRegion, stackRegion_slice _ 360 320 40 (by decide), bitsliceFrameRegion, leafStack, sp, encryptCallStack, BitVec.sub_sub]
  rfl

theorem SubWordLayout.of_sp {base : Val} {s t : Cpu} (r : SubWordLayout base s) (sp : t.regs.get .rsp = s.regs.get .rsp) :
    SubWordLayout base t := by
  have stack : subwordStackRegion t = subwordStackRegion s := congrArg (fun a => stackRegion a 360) sp
  have data : subwordDataRegion t = subwordDataRegion s := congrArg (fun a => planeRegion (a + 176#64)) sp
  exact ⟨by rw [stack]; exact r.stack, by rw [data]; exact r.data, r.literals,
    by rw [stack, data]; exact r.stackData, by rw [stack]; exact r.stackLiterals, by rw [data]; exact r.dataLiterals⟩

private theorem subword_literal_outside {base : Val} {s : Cpu} (r : SubWordLayout base s) (i : Fin literals.size) :
    OutsideSubWord s ((literalRegion base).base + BitVec.ofNat 64 i.val) := by
  have here := caller_region_contains_offset _ r.literals i.val i.isLt
  exact ⟨caller_outside_delta _ r.data _ (fun h => r.dataLiterals _ ⟨h, here⟩),
    caller_outside_delta _ r.stack _ (fun h => r.stackLiterals _ ⟨h, here⟩)⟩

set_option maxRecDepth 8192 in
private theorem subword_transpose_access (base : Val) (s : Cpu) (inverse : Bool) (r : SubWordLayout base s)
    (live : s.ms = none) (pc : s.rip = expandPC base (subWordTransposeSite inverse).offset)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    EncryptBitsliceAccess base (enterSubWordCall s (subWordTransposeSite inverse)) inverse := by
  let site := subWordTransposeSite inverse
  let ready := enterSubWordCall s site
  have dest : base + BitVec.ofNat 64 site.callee = encryptBitslicePC base := by cases inverse <;> rfl
  have atTarget : canonical (base + BitVec.ofNat 64 site.callee) = true := by
    rw [dest]; exact image _ (by decide)
  obtain ⟨call, data, mode, _⟩ := enter_subword_call_effect base s site live pc atTarget
  have entry : ready.rip = base + BitVec.ofNat 64 bitsliceOffset := call.pc.trans dest
  have frame := subword_transpose_slice s ready call.stack
  have frameValid : (bitsliceFrameRegion ready).Valid := by
    rw [← frame]; exact regionSlice_valid _ _ _ r.stack (by change _ ≤ 360; decide)
  have frameInside : ∀ p, (bitsliceFrameRegion ready).Contains p → (subwordStackRegion s).Contains p := by
    rw [← frame]; exact regionSlice_inside _ _ _ r.stack (by change _ ≤ 360; decide)
  have literals : CtrLiteralsLoaded base ready.mem := by
    intro i
    let p := (literalRegion base).base + BitVec.ofNat 64 i.val
    have link := regionSlice_valid (subwordStackRegion s) 352 8 r.stack (by change _ ≤ 360; decide)
    have inside := regionSlice_inside (subwordStackRegion s) 352 8 r.stack (by change _ ≤ 360; decide)
    have here : (literalRegion base).Contains p := caller_region_contains_offset _ r.literals _ i.isLt
    have away := caller_outside_delta (regionSlice (subwordStackRegion s) 352 8) link p
      (fun h => r.stackLiterals p ⟨inside p h, here⟩)
    rw [subword_call_slice] at away
    exact (call.outside p away).trans (loaded i)
  have direction : ready.regs.get .rsi = bitsliceDirectionAddress base inverse := by
    rw [mode]
    unfold SubWordCall.mode
    rw [pc]
    cases inverse <;> simp only [site, subWordTransposeSite, SubWordCall.mode, expandPC,
      SubWordCall.offset, bitsliceDirectionAddress, if_true, if_false, Bool.false_eq_true,
      BitVec.add_assoc] <;> rfl
  have slice := bitslice_direction_slice base inverse
  have fit : (if inverse then 160 else 152) + 8 ≤ (literalRegion base).bytes := by change _ ≤ 168; split <;> omega
  have modeValid : (⟨ready.regs.get .rsi, 8⟩ : Region).Valid := by
    rw [direction, ← slice]
    exact regionSlice_valid _ _ _ r.literals fit
  have modeInside : ∀ p, (⟨ready.regs.get .rsi, 8⟩ : Region).Contains p → (literalRegion base).Contains p := by
    rw [direction, ← slice]
    exact regionSlice_inside _ _ _ r.literals fit
  exact ⟨bitslice_branches_of_image image, loaded_bitslice_literals base ready.mem literals,
    bitslice_separation_of_regions base ready entry frameValid (by rw [data]; exact r.data) r.literals
      (by rw [data]; exact disjoint_subsets r.stackData frameInside (fun _ h => h))
      (disjoint_subsets r.stackLiterals frameInside (fun _ h => h)) modeValid
      (disjoint_subsets r.stackLiterals frameInside modeInside), direction,
    by rw [direction]; exact loaded_bitslice_direction base ready.mem literals inverse⟩

set_option maxRecDepth 8192 in
theorem subword_access_of_regions (base : Val) (s : Cpu) (r : SubWordLayout base s)
    (live : s.ms = none) (pc : s.rip = expandPC base 0xb2)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    SubWordAccess base s := by
  let packed := subWordForward s
  let substituted := subWordSubstituted s
  let ready := enterSubWordCall packed .substitution
  have transpose : canonical (encryptBitslicePC base) = true := image _ (by decide)
  have retForward : canonical (expandPC base 0xc6) = true := image _ (by decide)
  have retSub : canonical (expandPC base 0xd3) = true := image _ (by decide)
  have retInverse : canonical (expandPC base 0xe7) = true := image _ (by decide)
  have targets := encrypt_round_targets_of_image image
  have forward := subword_transpose_access base s false r live pc image loaded
  have packedEffect := subword_transpose_effect base s false live pc transpose retForward forward
  have packedLayout : SubWordLayout base packed := r.of_sp packedEffect.stack
  obtain ⟨call, arg, _, _⟩ := enter_subword_call_effect base packed .substitution packedEffect.live packedEffect.pc targets.sbox
  have frame : sboxFrameRegion ready = subwordStackRegion packed := by
    unfold sboxFrameRegion sboxStack leafStack subwordStackRegion stackRegion
    rw [call.stack, encryptCallStack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have box := sbox_separation_of_regions ready (by rw [frame]; exact packedLayout.stack)
    (by rw [arg]; exact packedLayout.data) (by rw [frame, arg]; exact packedLayout.stackData)
  have subEffect := subword_substitution_effect base packed packedEffect.live packedEffect.pc targets.sbox targets.sboxCode retSub box
  have subLayout : SubWordLayout base substituted := packedLayout.of_sp subEffect.stack
  have finalLiterals : CtrLiteralsLoaded base substituted.mem := fun i =>
    (subEffect.frame _ (subword_literal_outside packedLayout i)).trans
      ((packedEffect.frame _ (subword_literal_outside r i)).trans (loaded i))
  have inverse := subword_transpose_access base substituted true subLayout subEffect.live subEffect.pc image finalLiterals
  exact ⟨forward, box, inverse, transpose, targets.sbox, targets.sboxCode, retForward, retSub, retInverse⟩

end Crypto.AES128CTR.X86_64
