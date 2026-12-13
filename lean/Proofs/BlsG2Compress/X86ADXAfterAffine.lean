import Proofs.BlsG2Compress.X86ADXThroughAffine

namespace Crypto.BlsG2Compress.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset frame_base_end)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)

set_option maxRecDepth 18000

structure Context {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  loaded : ∀ i : Image, loaded i.bytes (i.address base c.cpu) s
  stable : Readonly base c.cpu s

theorem context_initial {base : Val} (c : Invocation base) : Context c c.cpu :=
  ⟨c.loaded, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem context_after {base : Val} (c : Invocation base) {s t : Cpu} (ctx : Context c s)
    (held : ∀ p, ¬(scope base c.cpu).exclusive p → t.mem.read p = s.mem.read p) : Context c t := by
  refine ⟨?_, ?_⟩
  · intro i offset fits
    have hit : imageMember base c.cpu (i.address base c.cpu + BitVec.ofNat 64 offset) :=
      ⟨i, caller_region_contains_offset _ (c.validCode i) offset fits⟩
    exact (congrArg UInt8.ofBitVec (held _ (fun wrote => c.noCodeWrite _ wrote hit))).trans (ctx.loaded i offset fits)
  · constructor
    · intro p hit
      exact (held p (fun w => w.elim (fun o => c.inputOutput p ⟨hit,o⟩)
        (fun f => c.stackInput p ⟨f,hit⟩))).trans (ctx.stable.input p hit)
    · intro p hit
      exact (held p (fun w => c.noConstantWrite p w hit)).trans (ctx.stable.constants p hit)
    · intro p hit
      have outside : ¬(frame c.cpu).Contains p := by
        intro h
        have lower := hit.1
        have upper := h.2
        have endFrame := frame_base_end (stack c.cpu) 1784 c.stackAvailable
        change (stack c.cpu).toNat ≤ p.toNat at lower
        change p.toNat < (stack c.cpu - 1784#64).toNat + 1784 at upper
        change (stack c.cpu - 1784#64).toNat + 1784 = (stack c.cpu).toNat at endFrame
        omega
      exact (held p (fun w => w.elim (fun o => c.returnOutput p ⟨hit,o⟩) outside)).trans (ctx.stable.incoming p hit)

theorem Context.advance {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (ctx : Context c s) (run : LinkedReplay (family base) c.authority s events t) : Context c t :=
  context_after c ctx (fun p avoid => run.keeps_unwritable p (fun wrote => avoid (c.permissions.write p wrote)))

def coordinateValue (s : Cpu) (p : Val) : Crypto.BlsFp6Mul.Pair :=
  ((readLimbs s.mem p).value, (readLimbs s.mem (p + 48#64)).value)

structure AfterAffine {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  cursor : Cursor base c.cpu out 146
  mask : out.regs.get .r12 = (headEnd c.cpu).regs.get .r12
  pointValue : (coordinateValue out (affineArea c.cpu).base, coordinateValue out (affineY c.cpu).base) =
    Crypto.BlsG2Affine.reference (point c.cpu)
  platform : Crypto.X86_64.platformState out = Crypto.X86_64.platformState (affineEntry c.cpu)
  unchanged : ∀ p, ¬(regionSlice (frame c.cpu) 0 1712).Contains p →
    out.mem.read p = (affineEntry c.cpu).mem.read p
  context : Context c out

set_option maxHeartbeats 5200000 in
theorem affine_result {base : Val} (c : Invocation base) {out : Cpu}
    (result : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) out) : AfterAffine c out := by
  have en := affine_entry c
  have cur := (head_effect c).1
  have call := enter_effect .affine base (headEnd c.cpu) cur.pc cur.live (c.childCanonical .affine)
  have geo := affine_geometry en
  have val := result.value
  have ret := result.returns
  have sp := result.stack
  have regs := result.saved
  have kept := result.frame
  change Crypto.BlsG2Affine.X86_64.outputValue (affineEntry c.cpu) out =
    Crypto.BlsG2Affine.reference (Crypto.BlsG2Affine.X86_64.inputPoint (affineEntry c.cpu)) at val
  rw [affine_point c en.stable en.input] at val
  have value : (coordinateValue out (affineArea c.cpu).base, coordinateValue out (affineY c.cpu).base) =
      Crypto.BlsG2Affine.reference (point c.cpu) := by
    have y : (affineY c.cpu).base = (affineArea c.cpu).base + 96#64 := by
      rw [affine_y_eq, affine_area_eq]
    rw [y, ← en.output]
    change (coordinateValue out ((affineEntry c.cpu).regs.get .rsi + 0#64),
      coordinateValue out ((affineEntry c.cpu).regs.get .rsi + 96#64)) = _ at val
    simpa only [BitVec.add_zero] using val
  have unchanged (p : Val) (away : ¬(regionSlice (frame c.cpu) 0 1712).Contains p) :
      out.mem.read p = (affineEntry c.cpu).mem.read p := by
    apply kept p
    · change ¬(Crypto.BlsG2Affine.X86_64.frame (affineEntry c.cpu)).Contains p
      rw [geo.frame]
      exact fun h => away (regionSlice_subset _ 0 1512 0 1712 (frame_valid c) (by decide) (by decide)
        (by change 1712 ≤ 1784; decide) p h)
    · change ¬(Crypto.BlsG2Affine.X86_64.outputArea (affineEntry c.cpu)).Contains p
      rw [geo.output]
      exact fun h => away (regionSlice_subset _ 1520 192 0 1712 (frame_valid c) (by decide) (by decide)
        (by change 1712 ≤ 1784; decide) p h)
  have still := context_after c ⟨en.loaded, en.stable⟩ (fun p away => unchanged p (fun h =>
    away (.inr (Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c) (by change 0+1712 ≤ 1784; decide) p h))))
  refine ⟨⟨ret.trans en.link, ?_, ?_, ?_, result.live⟩, ?_, value, result.platform, unchanged, still⟩
  · change out.regs.get .rsp = stack c.cpu - 264#64
    rw [sp, show (affineCall c).cpu.regs.get .rsp = _ from en.stack, nested_link_eq]
    bv_omega
  · exact (regs 0).trans (call.input.trans cur.input)
  · exact (regs 1).trans (call.output.trans cur.output)
  · exact (regs 2).trans call.flags

end Crypto.BlsG2Compress.X86_64.ADX
