import Proofs.BlsG2Compress.X86FieldGeometry

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

local notation "Bytes" => Crypto.BlsFpToBytes.X86_64.StandardCall.Invocation
local notation "byteInput" => Crypto.BlsFpToBytes.X86_64.StandardCall.inputRegion
local notation "byteOutput" => Crypto.BlsFpToBytes.X86_64.StandardCall.outputRegion
local notation "byteWide" => Crypto.BlsFpToBytes.X86_64.StandardCall.wideStack
local notation "byteOwned" => Crypto.BlsFpToBytes.X86_64.StandardCall.ownedStack
local notation "byteLink" => Crypto.BlsFpToBytes.X86_64.StandardCall.linkageRegion
local notation "byteScope" => Crypto.BlsFpToBytes.X86_64.StandardCall.scope

inductive Coefficient
  | high | low

def Coefficient.child : Coefficient → Callee
  | .high => .toHigh
  | .low => .toLow

def Coefficient.sourceOffset : Coefficient → Nat
  | .high => 1568
  | .low => 1520

def Coefficient.outputOffset : Coefficient → Nat
  | .high => 0
  | .low => 48

def Coefficient.source (i : Coefficient) (s : Cpu) : Region := regionSlice (frame s) i.sourceOffset 48
def Coefficient.destination (i : Coefficient) (s : Cpu) : Region := regionSlice (output s) i.outputOffset 48

theorem Coefficient.source_bound (i : Coefficient) : i.sourceOffset + 48 ≤ 1784 := by cases i <;> decide
theorem Coefficient.output_bound (i : Coefficient) : i.outputOffset + 48 ≤ 96 := by cases i <;> decide
theorem Coefficient.link_before (i : Coefficient) : 1512 + 8 ≤ i.sourceOffset := by cases i <;> decide

def bytesEntry (i : Coefficient) (s : Cpu) : Cpu := entered i.child s

structure BytesEntry {base : Val} (c : Invocation base) (i : Coefficient) (s : Cpu) : Prop where
  pc : s.rip = Callee.toHigh.base base
  live : s.ms = none
  stackAddress : stack s = stack c.cpu - 272#64
  align : (stack s).toNat % 16 = 8
  input : byteInput s = i.source c.cpu
  output : byteOutput s = i.destination c.cpu
  link : s.mem.readSize .q (stack s) = i.child.resume base
  reduced : (readLimbs s.mem (byteInput s).base).value < Crypto.BlsFpNeg.modulus

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem bytes_entered {base : Val} (c : Invocation base) (i : Coefficient) {s : Cpu}
    (cur : Cursor base c.cpu s (i.child.offset - i.child.argumentBytes))
    (canonical : (readLimbs s.mem (i.source c.cpu).base).value < Crypto.BlsFpNeg.modulus) :
    BytesEntry c i (bytesEntry i s) := by
  have shape := enter_effect i.child base s cur.pc cur.live (c.childCanonical i.child)
  have addr : i.child.base base = Callee.toHigh.base base := by cases i <;> rfl
  have src : byteInput (bytesEntry i s) = i.source c.cpu := by
    change (⟨(entered i.child s).regs.get .rdi, 48⟩ : Region) = _
    rw [shape.first]
    cases i
    · change (⟨stack s + 48#64, 48⟩ : Region) = affineHigh c.cpu
      rw [cur.stack, affine_high_eq]
    · change (⟨stack s, 48⟩ : Region) = affineLow c.cpu
      rw [cur.stack, affine_low_eq]
  have dst : byteOutput (bytesEntry i s) = i.destination c.cpu := by
    change (⟨(entered i.child s).regs.get .rsi, 48⟩ : Region) = _
    rw [shape.second]
    cases i
    · change (⟨s.regs.get .rbp, 48⟩ : Region) = ⟨(output c.cpu).base + 0#64, 48⟩
      rw [cur.output, BitVec.add_zero]
    · change (⟨s.regs.get .rbp + 48#64, 48⟩ : Region) = ⟨(output c.cpu).base + 48#64, 48⟩
      rw [cur.output]
  refine ⟨shape.pc.trans addr, shape.live, field_launch c cur, child_stack_aligned c cur, src, dst, link_read i.child c cur, ?_⟩
  rw [src]
  have memory : readLimbs (bytesEntry i s).mem (i.source c.cpu).base =
      readLimbs s.mem (i.source c.cpu).base := by
    apply limbs_agree _ (regionSlice_valid _ _ _ (frame_valid c) i.source_bound)
    intro p held
    exact nested_link_unchanged c cur p (fun h =>
      regionSlices_disjoint _ _ _ _ _ (frame_valid c) i.link_before i.source_bound p ⟨h, held⟩)
  rwa [memory]

private theorem owned_or_link {base : Val} (c : Invocation base) (p : Val)
    (wide : (regionSlice (frame c.cpu) 1232 288).Contains p) :
    (spill c.cpu 280).Contains p ∨ (nestedLink c.cpu).Contains p := by
  by_cases owned : (spill c.cpu 280).Contains p
  · exact .inl owned
  · apply Or.inr
    have valid := frame_valid c
    change (frame c.cpu).base.toNat + 1784 ≤ 2^64 at valid
    change ¬(regionSlice (frame c.cpu) 1232 280).Contains p at owned
    change (regionSlice (frame c.cpu) 1512 8).Contains p
    unfold Region.Contains regionSlice at owned wide ⊢
    have low : (frame c.cpu).base.toNat + 1232 < 2^64 := by omega
    have high : (frame c.cpu).base.toNat + 1512 < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.mod_eq_of_lt (by simpa only [Nat.reducePow] using low),
      Nat.mod_eq_of_lt (by simpa only [Nat.reducePow] using high)] at owned wide ⊢
    omega

set_option maxRecDepth 21000 in
set_option maxHeartbeats 5600000 in
noncomputable def bytesInvocation {base : Val} {c : Invocation base} {s : Cpu} {i : Coefficient}
    (e : BytesEntry c i s) (ctx : Context c s) : Bytes (Callee.toHigh.base base) := by
  let base' := Callee.toHigh.base base
  let grants := byteScope base' s
  let a := childAuthority c.authority grants
  have wide : byteWide s = regionSlice (frame c.cpu) 1232 288 := field_frame _ _ e.stackAddress
  have own : byteOwned s = spill c.cpu 280 := field_owned _ _ e.stackAddress
  have link : byteLink s = nestedLink c.cpu := by
    change (⟨stack s,8⟩ : Region) = _
    rw [e.stackAddress,nested_link_eq]
  have srcInside (p : Val) (h : (byteInput s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) i.source_bound p (by change (i.source c.cpu).Contains p; rwa [← e.input])
  have dstInside (p : Val) (h : (byteOutput s).Contains p) : (output c.cpu).Contains p :=
    regionSlice_inside _ _ _ c.validOutput i.output_bound p (by change (i.destination c.cpu).Contains p; rwa [← e.output])
  have srcApart (p : Val) (h : (byteInput s).Contains p) : ¬(byteOutput s).Contains p :=
    fun w => c.stackOutput p ⟨srcInside p h,dstInside p w⟩
  have stackInside (p : Val) (h : (byteWide s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by decide : 1232+288 ≤ 1784) p (wide ▸ h)
  have ownInside (p : Val) (h : (byteOwned s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ 1232 280 (frame_valid c) (by decide : 1232+280 ≤ 1784) p (by change (spill c.cpu 280).Contains p; rwa [← own])
  have math := constants_stable c ctx.stable
  refine {
    cpu := s, authority := a, pc := e.pc, live := e.live
    images := fun r => ctx.loaded (.toBytes r)
    stackAlign := e.align
    inputAlign := ?_
    outputAlign := ?_
    constantAlign := by rw [bytes_pool]; exact math.modulusAligned
    stackValid := wide.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by decide : 1232+288 ≤ 1784)
    imageValid := fun r => c.validCode (.toBytes r)
    inputValid := e.input.symm ▸ regionSlice_valid _ _ _ (frame_valid c) i.source_bound
    outputValid := e.output.symm ▸ regionSlice_valid _ _ _ c.validOutput i.output_bound
    constantsValid := by rw [bytes_pool]; exact math.modulusValid
    stackInput := ?_
    stackOutput := fun p h => c.stackOutput p ⟨stackInside p h.1,dstInside p h.2⟩
    stackConstants := fun p h => c.noConstantWrite p (.inr (stackInside p h.1)) (.inr (.inl h.2))
    stackImages := fun r p h => c.noCodeWrite p (.inr (stackInside p h.1)) ⟨.toBytes r,h.2⟩
    outputImages := fun r p h => c.noCodeWrite p (.inl (dstInside p h.1)) ⟨.toBytes r,h.2⟩
    outputInput := fun p h => srcApart p h.2 h.1
    outputConstants := fun p h => c.noConstantWrite p (.inl (dstInside p h.1)) (.inr (.inl h.2))
    imageRights := fun r p h => ⟨(image_exec_at c (.toBytes r) p h).1,
      (image_exec_at c (.toBytes r) p h).2,.inl (.inl ⟨r,h⟩)⟩
    codeReadOnly := fun p exec write => (c.codeRights .wrapper).separate p exec.1 write.1
    readInput := fun p h => ⟨(c.readFrame p (srcInside p h)).1,(c.readFrame p (srcInside p h)).2,
      .inl (.inr (.inr (.inr ⟨h,srcApart p h⟩)))⟩
    readConstants := fun p h => ⟨(c.readConstants p (.inr (.inl h))).1,(c.readConstants p (.inr (.inl h))).2,
      .inl (.inr (.inl h))⟩
    readStack := ?_
    writeStack := fun p h => ⟨(c.writeFrame p (ownInside p h)).1,(c.writeFrame p (ownInside p h)).2,.inl h⟩
    writeOutput := fun p h => ⟨(c.writeOutput p (dstInside p h)).1,(c.writeOutput p (dstInside p h)).2,.inr h⟩
    returnCanonical := ?_
    inputCanonical := e.reduced
    modulusImage := by rw [to_bytes_multiply]; exact math.modulusValue
    inverseImage := ?_
    permissions := child_scoped _ _ }
  · rw [e.input]
    cases i
    · change (affineHigh c.cpu).base.toNat % 8 = 0
      rw [affine_high_eq]
      exact workspace_aligned c 48#64 (by decide)
    · change (affineLow c.cpu).base.toNat % 8 = 0
      rw [affine_low_eq]
      simpa only [BitVec.add_zero] using workspace_aligned c 0#64 (by decide)
  · rw [e.output]
    cases i
    · change ((output c.cpu).base + 0#64).toNat % 8 = 0
      rw [BitVec.add_zero]
      exact c.alignedOutput
    · change ((output c.cpu).base + 48#64).toNat % 8 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, c.alignedOutput]
      decide
  · rw [wide,e.input]
    exact regionSlices_disjoint _ 1232 288 i.sourceOffset 48 (frame_valid c)
      (by cases i <;> decide) i.source_bound
  · intro p h
    have authority := c.readFrame p (stackInside p h)
    refine ⟨authority.1, authority.2, ?_⟩
    rcases owned_or_link c p (wide ▸ h) with stored | resume
    · exact .inr (.inl (own.symm ▸ stored))
    · exact .inl (.inr (.inr (.inl (link.symm ▸ resume))))
  · change canonical (s.mem.readSize .q (stack s)) = true
    rw [e.link]
    exact return_link_canonical i.child c
  · rw [to_bytes_multiply]
    unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact math.inverseValue

theorem bytesInvocation_cpu {base : Val} {c : Invocation base} {s : Cpu} {i : Coefficient}
    (e : BytesEntry c i s) (ctx : Context c s) : (bytesInvocation e ctx).cpu = s := rfl

theorem bytesInvocation_authority {base : Val} {c : Invocation base} {s : Cpu} {i : Coefficient}
    (e : BytesEntry c i s) (ctx : Context c s) :
    (bytesInvocation e ctx).authority = childAuthority c.authority (byteScope (Callee.toHigh.base base) s) := rfl

end Crypto.BlsG2Compress.X86_64
