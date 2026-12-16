import Proofs.BlsG2MulNegX.X86Mul

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4300000
namespace Crypto.BlsG2MulNegX.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Neg.X86_64 (frameRegion codeRegion returnRegion stack)
open Crypto.Keccak256 (byteLength)
variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s : Cpu}

structure NegReady (c : Invocation base) (s : Cpu) extends Nested c s where
  pc : s.rip = negBase base
  ret : s.mem.readSize .q (s.regs.get .rsp) = base+46#64
  src : BlsG2Neg.X86_64.source s = pos c.cpu
  dst : BlsG2Neg.X86_64.destination s = neg c.cpu
  value : Holds (byteView s.mem) (pos c.cpu) (positive (inputPoint c.cpu))

namespace NegReady

theorem frame (h : NegReady c s) : frameRegion s = slice (stackRegion c.cpu) 2968 128 := by
  change Region.mk (s.regs.get .rsp-128#64) 128 =
    Region.mk (c.cpu.regs.get .rsp-3160#64+2968#64) 128
  rw [h.sp,activeStack]
  congr 1
  bv_omega

theorem inside (h : NegReady c s) (p : Val) (hit : (frameRegion s).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [h.frame] at hit
  exact slice_inside _ 2968 128 (c.destValid .stack) (by change _ ≤ 3160;decide) (by decide) p hit

theorem away (h : NegReady c s) : (frameRegion s).Disjoint (entrySaved c.cpu) := by
  rw [h.frame,saved_eq]
  exact slices_disjoint _ 2968 128 3112 48 (c.destValid .stack) (by decide)
    (by change _ ≤ 3160;decide) (by decide) (by decide)

theorem ret_region (h : NegReady c s) : returnRegion s = childLink c.cpu := by
  change Region.mk (s.regs.get .rsp) 8 = Region.mk (childLink c.cpu).base 8
  rw [h.sp,link_base]

theorem ret_away (h : NegReady c s) : (frameRegion s).Disjoint (returnRegion s) := by
  rw [h.frame,h.ret_region]
  exact slices_disjoint _ 2968 128 3096 8 (c.destValid .stack) (by decide)
    (by change _ ≤ 3160;decide) (by decide) (by decide)

theorem located (c : Invocation base) (r : BlsG2Neg.X86_64.Image) :
    codeRegion (negBase base) r = imageRegion c.cpu (.neg r) := by
  simp only [codeRegion,imageRegion,FullImage.addr,FullImage.bytes,c.pc]

theorem codeRights (c : Invocation base) (p : Val) (r : BlsG2Neg.X86_64.Image)
    (hit : (codeRegion (negBase base) r).Contains p) : canonical p = true ∧ c.authority.executable p := by
  rw [located c r] at hit
  let reg := imageRegion c.cpu (.neg r)
  have bounds : reg.base.toNat ≤ p.toNat ∧ p.toNat < reg.base.toNat + reg.bytes := hit
  let i := p.toNat - reg.base.toNat
  have small : i < reg.bytes := by unfold i;omega
  have iv : i < 2^64 := by unfold i;omega
  have eq : reg.base + BitVec.ofNat 64 i = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt iv]
    unfold i
    rw [Nat.add_sub_of_le bounds.1, Nat.mod_eq_of_lt (by omega)]
  rw [← eq]
  exact c.executeCode (.neg r) i small

def resources (h : NegReady c s) : BlsG2Neg.X86_64.Invocation (negBase base) := by
  have valid : (frameRegion s).Valid := by
    rw [h.frame];exact slice_valid _ _ _ (c.destValid .stack) (by change _ ≤ 3160;decide) (by decide)
  have framePos : (frameRegion s).Disjoint (BlsG2Neg.pointRegion (BlsG2Neg.X86_64.source s)) := by
    rw [h.src]
    exact fun p hit => c.disjoint .stack .pos (by decide) p ⟨h.inside p hit.1,hit.2⟩
  have frameNeg : (frameRegion s).Disjoint (BlsG2Neg.pointRegion (BlsG2Neg.X86_64.destination s)) := by
    rw [h.dst]
    exact fun p hit => c.disjoint .stack .neg (by decide) p ⟨h.inside p hit.1,hit.2⟩
  refine {
    cpu := s
    callerAuthority := c.authority
    pc := h.pc
    live := h.live
    loadedImage := fun r => by
      have code := h.toCurrent.images (.neg r)
      simp only [FullImage.addr,FullImage.bytes,c.pc] at code
      exact code
    stackAligned := h.toNested.aligned
    stackRoom := by
      have bound := c.destValid .stack
      change (stackRegion c.cpu).base.toNat + 3160 ≤ 2^64 at bound
      have eq : stack s = (stackRegion c.cpu).base + 3096#64 := by
        change s.regs.get .rsp = (childLink c.cpu).base
        rw [h.sp,link_base]
      rw [eq,BitVec.toNat_add]
      change 128 ≤ ((stackRegion c.cpu).base.toNat + 3096) % 2^64
      omega
    returnCanonical := by unfold stack;rw [h.ret];exact c.negReturn
    sourceAligned := by rw [h.src];exact c.alignedPos
    destinationAligned := by rw [h.dst];exact c.alignedNeg
    sourceExtent := by rw [h.src];exact c.destValid .pos
    destinationExtent := by rw [h.dst];exact c.destValid .neg
    frameExtent := valid
    returnExtent := by rw [h.ret_region];exact c.link_valid
    codeExtent := fun r => by rw [located c r];exact c.codeExtent (.neg r)
    fpModulusExtent := c.sourceValid .negModulus
    point := by rw [h.src];exact neg_input h.value
    constants := h.toCurrent.neg_modulus
    pointsDisjoint := by rw [h.src,h.dst];exact c.disjoint .pos .neg (by decide)
    frameSource := framePos
    frameDestination := frameNeg
    separation := ?_
    callerCode := by rintro p ⟨r,hit⟩;exact codeRights c p r hit
    callerRead := ?_
    callerWrite := ?_ }
  · rintro p shared (dst|fr)
    · rw [h.dst] at dst
      rcases shared with ⟨r,code⟩|modulus|input|ret
      · rw [located c r] at code;exact c.separate .neg (.neg r) p ⟨dst,code⟩
      · exact c.immutable .neg .negModulus p ⟨dst,modulus⟩
      · exact input.2 (by rw [h.dst];exact dst)
      · rw [h.ret_region] at ret;exact c.disjoint .neg .stack (by decide) p ⟨dst,c.link_inside p ret⟩
    · rcases shared with ⟨r,code⟩|modulus|input|ret
      · rw [located c r] at code;exact c.separate .stack (.neg r) p ⟨h.inside p fr,code⟩
      · exact c.immutable .stack .negModulus p ⟨h.inside p fr,modulus⟩
      · exact framePos p ⟨fr,input.1⟩
      · exact h.ret_away p ⟨fr,ret⟩
  · rintro p (src|ret|fr|modulus)
    · rw [h.src] at src;exact c.readDest .pos p src
    · rw [h.ret_region] at ret;exact c.readDest .stack p (c.link_inside p ret)
    · exact c.readDest .stack p (h.inside p fr)
    · exact c.reads .negModulus p modulus
  · rintro p (dst|fr)
    · rw [h.dst] at dst;exact c.writes .neg p dst
    · exact c.writes .stack p (h.inside p fr)

end NegReady
#print axioms NegReady.resources
end Crypto.BlsG2MulNegX.X86_64
