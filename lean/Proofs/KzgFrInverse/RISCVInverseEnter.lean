import Proofs.KzgFrInverse.RISCVFramePath

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid stackRegion_slice)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)

def inverseCallCode := placeExponent ++ [enterPower]
def prepared (s : CPU) := framed 0 s
def enteredPower (s : CPU) := run inverseCallCode (prepared s)

def inverseEnterEvents (s : CPU) : List (List Access) :=
  observations (frame 0) s ++ observations inverseCallCode (prepared s)

theorem inverse_call_checked : checkFragment .inverse 0x1c inverseCallCode = true := by decide +kernel

theorem inverse_save_base (s : CPU) : (inverseSaved s).base = s.reg 2#5 - 112#64 := by
  unfold inverseSaved totalStack
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem inverse_save_valid {base : Addr} (c : Invocation base) : (inverseSaved c.cpu).Valid :=
  regionSlice_valid _ 256 104 c.stack_extent (by change 360 ≤ 368; decide)

theorem inverse_save_contains {base : Addr} (c : Invocation base) (p : Addr) (h : (inverseSaved c.cpu).Contains p) :
    (totalStack c.cpu).Contains p := regionSlice_inside _ 256 104 c.stack_extent (by change 360 ≤ 368; decide) p h

private theorem inverse_save_grants {base : Addr} (c : Invocation base) (i : Fin 13) :
    (Access.write (stackBase 0 c.cpu + BitVec.ofNat 64 (0 + 8 * i.val)) .double).permitted c.cpu.mem = true := by
  have baseEq : stackBase 0 c.cpu = (inverseSaved c.cpu).base := (inverse_save_base c.cpu).symm
  have align : (inverseSaved c.cpu).base.toNat % 8 = 0 := by
    rw [inverse_save_base, BitVec.toNat_sub]
    have h := c.stackAligned
    have hi := (c.cpu.reg 2#5).isLt
    change (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
    omega
  rw [baseEq, Nat.zero_add]
  exact write_access c.cpu.mem _ (inverse_save_valid c) align
    (fun p inSave => c.stackWrite p (inverse_save_contains c p inSave)) (8 * i.val)
      (by omega) (by change 8 * i.val + 8 ≤ 104; have := i.isLt; omega)

theorem Invocation.enter_power {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (inverseEnterEvents c.cpu) (enteredPower c.cpu) := by
  have savedPath := FrameSite.inverse.enter c.pc c.code (c.code_grants .inverse) (inverse_save_grants c)
  have pc : (prepared c.cpu).pc = Routine.inverse.address base + BitVec.ofNat 64 0x1c := by
    change (framed 0 c.cpu).pc = _
    rw [(entered_frame_matches c.cpu).1, Crypto.HMACSHA256.RISCV64.enteredFrame_pc, c.pc]
    rfl
  have code := savedPath.keeps_code c.code
  have exec := savedPath.keeps_exec (c.code_grants .inverse)
  have grants : DataGrants inverseCallCode (prepared c.cpu) := ⟨rfl, rfl, rfl, trivial⟩
  exact savedPath.append (fragment_replay inverse_call_checked pc code exec grants)

structure EnteredPower (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = powerBase base
  sp : t.reg 2#5 = s.reg 2#5 - 112#64
  destination : t.reg 10#5 = s.reg 10#5
  source : t.reg 11#5 = s.reg 11#5
  exponent : t.reg 12#5 = (linkedExponent base).base
  link : t.reg 1#5 = base + 0x28#64
  memory : t.mem = (prepared s).mem

theorem entered_power_effect {base : Addr} {s : CPU} (entry : s.pc = base) :
    EnteredPower base s (enteredPower s) := by
  let u := prepared s
  let p := run placeExponent u
  have framePC : u.pc = base + 0x1c#64 := by
    change (framed 0 s).pc = _
    rw [(entered_frame_matches s).1, Crypto.HMACSHA256.RISCV64.enteredFrame_pc, entry]
  have before (r : Reg) (neq : r ≠ 2#5) : u.reg r = s.reg r := by
    change (framed 0 s).reg r = _
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .key _ _ neq
  have sp : u.reg 2#5 = s.reg 2#5 - 112#64 := by
    change (framed 0 s).reg 2#5 = _
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_sp .key s
  obtain ⟨pc, mem, exp, dest, source, stack⟩ := exponent_pointer base u framePC
  obtain ⟨target, link, same, destCall, sourceCall, expCall, spCall⟩ := call_power base p pc
  exact ⟨target, spCall.trans (stack.trans sp), destCall.trans (dest.trans (before _ (by decide))),
    sourceCall.trans (source.trans (before _ (by decide))), expCall.trans exp, link, same.trans mem⟩

end Crypto.Kzg.FrInverse.RISCV64
