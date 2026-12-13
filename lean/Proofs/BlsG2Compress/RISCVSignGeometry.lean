import Proofs.BlsG2Compress.RISCVAfterBytes

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

local notation "Inv" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.Invocation
local notation "source" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.inputRegion
local notation "dest" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.outputRegion
local notation "work" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.stackRegion

def signWork (origin : CPU) : Region := regionSlice (frame origin) 1120 528

def signEntry (s : CPU) : CPU := entered .signBit s

structure SignGeometry {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = Callee.signBit.base base
  sp : s.reg 2#5 = c.cpu.reg 2#5 - 320#64
  returnAddress : s.reg 1#5 = Callee.signBit.resume base
  input : source s = affineY c.cpu
  output : dest s = signArea c.cpu
  stack : work s = signWork c.cpu

theorem sign_geometry {base : Addr} (c : Invocation base) {s : CPU}
    (successor : Cursor base c.cpu s 92) : SignGeometry c (signEntry s) := by
  have entry := enter_effect .signBit base s successor.pc
  refine ⟨entry.pc, entry.stack.trans successor.stack, entry.link, ?_, ?_, ?_⟩
  · change (⟨(signEntry s).reg 10#5, 96⟩ : Region) = _
    rw [signEntry, entry.first]
    change (⟨s.reg 2#5 + 96#64, 96⟩ : Region) = _
    rw [successor.stack, affine_y_eq]
  · change (⟨(signEntry s).reg 11#5, 8⟩ : Region) = _
    rw [signEntry, entry.second]
    change (⟨s.reg 2#5 + 192#64, 8⟩ : Region) = _
    rw [successor.stack, sign_area_eq]
  · change (⟨(signEntry s).reg 2#5 - 528#64, 528⟩ : Region) = _
    rw [signEntry, entry.stack, successor.stack, BitVec.sub_sub, signWork, frame,
      Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem sign_work_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (signWork c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1120+528 ≤ 1968; decide) p held

theorem sign_input_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (affineY c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1744+96 ≤ 1968; decide) p held

theorem sign_output_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (signArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1840+8 ≤ 1968; decide) p held

theorem sign_exclusive {base : Addr} {c : Invocation base} {s : CPU} (geo : SignGeometry c s) (p : Addr)
    (held : (Crypto.BlsFp2SignBit.RISCV64.StandardCall.scope (Callee.signBit.base base) s).exclusive p) :
    (scope base c.cpu).exclusive p := by
  change (dest s).Contains p ∨ (work s).Contains p at held
  rw [geo.output, geo.stack] at held
  exact .inr (held.elim (sign_output_inside c p) (sign_work_inside c p))

end Crypto.BlsG2Compress.RISCV64
