import Proofs.BlsFp6AddStandard.X86Entry
import Proofs.BlsFp2AddStandard.X86Ambient

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2AddStandard.X86_64 (words_same)
open Crypto.BlsFp6Mul.X86_64 (Subset)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

local notation "Fp2" => Crypto.BlsFp2AddStandard.X86_64.Call
local notation "lowFrame" => Crypto.BlsFp2AddStandard.X86_64.frame
local notation "link" => Crypto.BlsFp2AddStandard.X86_64.outerLink

structure Ready {sha : Bool} {base : Val} (c : Call sha base) (i : Fin 3) (s : Cpu) : Prop where
  pc : s.rip = childBase sha base
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 32#64
  linkWord : s.mem.readSize .q (link s).base = resume base i
  a : Crypto.BlsFp2AddStandard.X86_64.left s = lane (left c.cpu) i
  b : Crypto.BlsFp2AddStandard.X86_64.right s = lane (right c.cpu) i
  out : Crypto.BlsFp2AddStandard.X86_64.dst s = lane (dst c.cpu) i

theorem frame_shape {sha : Bool} {base : Val} {c : Call sha base} {i s} (h : Ready c i s) :
    lowFrame s = regionSlice (frame c.cpu) 0 32 := by
  unfold Crypto.BlsFp2AddStandard.X86_64.frame regionSlice frame
  simp [h.stack, BitVec.sub_sub]

theorem link_shape {sha : Bool} {base : Val} {c : Call sha base} {i s} (h : Ready c i s) :
    link s = regionSlice (frame c.cpu) 32 8 := by
  unfold Crypto.BlsFp2AddStandard.X86_64.outerLink regionSlice frame
  simp [h.stack]
  bv_omega

theorem frame_inside {sha : Bool} {base : Val} {c : Call sha base} {i s} (h : Ready c i s) {p : Val}
    (hit : (lowFrame s).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackExtent (by change 32 ≤ 64; decide) p (frame_shape h ▸ hit)

theorem link_inside {sha : Bool} {base : Val} {c : Call sha base} {i s} (h : Ready c i s) {p : Val}
    (hit : (link s).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackExtent (by change 40 ≤ 64; decide) p (link_shape h ▸ hit)

theorem inputs_held {sha : Bool} {base : Val} {c : Call sha base} {s : Cpu} {events : List Event}
    (path : LinkedReplay (family sha base) (clipped c) c.cpu events s) {r : Region}
    (outsideStack : (frame c.cpu).Disjoint r) (outsideDst : (dst c.cpu).Disjoint r)
    {p : Val} (hit : r.Contains p) : s.mem.read p = c.cpu.mem.read p :=
  path.keeps_unwritable p (fun write => write.2.elim
    (fun stack => outsideStack p ⟨stack, hit⟩) (fun out => outsideDst p ⟨out, hit⟩))

def child_call {sha : Bool} {base : Val} {c : Call sha base} {i s} {events : List Event}
    (path : LinkedReplay (family sha base) (clipped c) c.cpu events s) (h : Ready c i s) :
    Fp2 sha (childBase sha base) := by
  have a p (hit : (Crypto.BlsFp2AddStandard.X86_64.left s).Contains p) : (left c.cpu).Contains p :=
    lane_member rfl c.leftExtent (h.a ▸ hit)
  have b p (hit : (Crypto.BlsFp2AddStandard.X86_64.right s).Contains p) : (right c.cpu).Contains p :=
    lane_member rfl c.rightExtent (h.b ▸ hit)
  have out p (hit : (Crypto.BlsFp2AddStandard.X86_64.dst s).Contains p) : (dst c.cpu).Contains p :=
    lane_member rfl c.dstExtent (h.out ▸ hit)
  have stackMin : 32 ≤ (s.regs.get .rsp).toNat := by
    rw [h.stack, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ _; have := c.stackNoWrap; omega))]
    change 32 ≤ (c.cpu.regs.get .rsp).toNat - 32
    have := c.stackNoWrap
    omega
  have stackAlign : (s.regs.get .rsp).toNat % 16 = 8 := by
    rw [h.stack, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ _; have := c.stackNoWrap; omega))]
    change ((c.cpu.regs.get .rsp).toNat - 32) % 16 = 8
    have := c.stackNoWrap
    have := c.alignedSP
    omega
  refine {
    cpu := s, authority := clipped c, pc := h.pc, live := h.live
    wrapperLoaded := path.keeps_code (loaded_authority c (.child .wrapper)) c.childLoaded
    scalarLoaded := path.keeps_code (loaded_authority c (.child .add)) c.scalarLoaded
    wrapperExtent := c.childExtent, scalarExtent := c.scalarExtent, poolExtent := c.poolExtent
    stackExtent := (frame_shape h).symm ▸ regionSlice_valid _ _ _ c.stackExtent (by change 32 ≤ 64; decide)
    leftExtent := h.a.symm ▸ lane_valid rfl c.leftExtent i
    rightExtent := h.b.symm ▸ lane_valid rfl c.rightExtent i
    dstExtent := h.out.symm ▸ lane_valid rfl c.dstExtent i
    linkExtent := (link_shape h).symm ▸ regionSlice_valid _ _ _ c.stackExtent (by change 40 ≤ 64; decide)
    stackNoWrap := stackMin, alignedSP := stackAlign
    alignedLeft := h.a.symm ▸ lane_aligned c.alignedLeft i
    alignedRight := h.b.symm ▸ lane_aligned c.alignedRight i
    alignedOut := h.out.symm ▸ lane_aligned c.alignedOut i
    canonicalReturn := h.linkWord.symm ▸ resume_target c i
    outputLeft := fun p ⟨l,r⟩ => c.outputLeft p ⟨out p l,a p r⟩
    outputRight := fun p ⟨l,r⟩ => c.outputRight p ⟨out p l,b p r⟩
    outputWrapper := fun p ⟨l,r⟩ => c.outputChild p ⟨out p l,r⟩
    outputScalar := fun p ⟨l,r⟩ => c.outputScalar p ⟨out p l,r⟩
    outputPool := fun p ⟨l,r⟩ => c.outputPool p ⟨out p l,r⟩
    outputLink := fun p ⟨l,r⟩ => c.stackDst p ⟨link_inside h r,out p l⟩
    stackLeft := fun p ⟨l,r⟩ => c.stackLeft p ⟨frame_inside h l,a p r⟩
    stackRight := fun p ⟨l,r⟩ => c.stackRight p ⟨frame_inside h l,b p r⟩
    stackDst := fun p ⟨l,r⟩ => c.stackDst p ⟨frame_inside h l,out p r⟩
    stackWrapper := fun p ⟨l,r⟩ => c.stackChild p ⟨frame_inside h l,r⟩
    stackScalar := fun p ⟨l,r⟩ => c.stackScalar p ⟨frame_inside h l,r⟩
    stackPool := fun p ⟨l,r⟩ => c.stackPool p ⟨frame_inside h l,r⟩
    stackLink := ?_
    execWrapper := fun p hit => ⟨(c.execChild p hit).1, (c.execChild p hit).2, .inr (.inl hit)⟩
    execScalar := fun p hit => ⟨(c.execScalar p hit).1, (c.execScalar p hit).2, .inr (.inr hit)⟩
    readLeft := fun p hit => ⟨(c.readLeft p (a p hit)).1, (c.readLeft p (a p hit)).2,
      .inl (.inr (.inr (.inr (.inr (.inl (a p hit))))))⟩
    readRight := fun p hit => ⟨(c.readRight p (b p hit)).1, (c.readRight p (b p hit)).2,
      .inl (.inr (.inr (.inr (.inr (.inr (.inl (b p hit)))))))⟩
    readPool := fun p hit => ⟨(c.readPool p hit).1, (c.readPool p hit).2,
      .inl (.inr (.inr (.inr (.inl hit))))⟩
    readFrame := fun p hit => ⟨(c.readFrame p (frame_inside h hit)).1, (c.readFrame p (frame_inside h hit)).2,
      .inr (.inl (frame_inside h hit))⟩
    readLink := fun p hit => ⟨(c.readFrame p (link_inside h hit)).1, (c.readFrame p (link_inside h hit)).2,
      .inr (.inl (link_inside h hit))⟩
    readOut := fun p hit => ⟨(c.readOut p (out p hit)).1, (c.readOut p (out p hit)).2, .inr (.inr (out p hit))⟩
    writeFrame := fun p hit => ⟨(c.writeFrame p (frame_inside h hit)).1, (c.writeFrame p (frame_inside h hit)).2,
      .inl (frame_inside h hit)⟩
    writeOut := fun p hit => ⟨(c.writeOut p (out p hit)).1, (c.writeOut p (out p hit)).2, .inr (out p hit)⟩
    modulusMatches := (words_same c.cpu s _ rfl c.poolExtent
      (fun _ => inputs_held path c.stackPool c.outputPool)).trans c.modulusMatches
    canonicalLeft := ?_
    canonicalRight := ?_ }
  · rw [frame_shape h, link_shape h]
    exact regionSlices_disjoint _ 0 32 32 8 c.stackExtent (by decide) (by change 40 ≤ 64; decide)
  · intro hi
    rw [h.a]
    change (memoryWords s (coefficient (left c.cpu) i hi).base).value < _
    unfold coefficient
    rw [words_same c.cpu s _ rfl
      (Crypto.BlsFp2AddStandard.X86_64.lane_valid rfl (lane_valid rfl c.leftExtent i) hi)
      (fun _ hit => inputs_held path c.stackLeft c.outputLeft
        (lane_member rfl c.leftExtent
          (Crypto.BlsFp2AddStandard.X86_64.lane_member rfl (lane_valid rfl c.leftExtent i) hit)))]
    exact c.canonicalLeft i hi
  · intro hi
    rw [h.b]
    change (memoryWords s (coefficient (right c.cpu) i hi).base).value < _
    unfold coefficient
    rw [words_same c.cpu s _ rfl
      (Crypto.BlsFp2AddStandard.X86_64.lane_valid rfl (lane_valid rfl c.rightExtent i) hi)
      (fun _ hit => inputs_held path c.stackRight c.outputRight
        (lane_member rfl c.rightExtent
          (Crypto.BlsFp2AddStandard.X86_64.lane_member rfl (lane_valid rfl c.rightExtent i) hit)))]
    exact c.canonicalRight i hi

end Crypto.BlsFp6AddStandard.X86_64
