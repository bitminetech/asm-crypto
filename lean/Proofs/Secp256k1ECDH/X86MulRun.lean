import Proofs.Secp256k1ECDH.X86MulInvocation

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_write64 savedReg Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

private theorem kept_local {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (place : Placement base a s) (yes : valid (inputValue s) = true) (n : Nat)
    (fits : 920 + n + 32 ≤ 1264) :
    readLimbs (byteView (mulEntered s).mem) (local32 s n).base =
      readLimbs (byteView (mulPrepared s).mem) (local32 s n).base := by
  have e := enter_mul c place yes
  have prep := prepare_mul c yes
  have valid := regionSlice_valid _ (920 + n) 32 c.stackRead.valid (by change 920 + n + 32 ≤ 1264; exact fits)
  have slot := regionSlice_valid _ 912 8 c.stackRead.valid (by change 920 ≤ 1264; decide)
  have sep := regionSlices_disjoint (frame s) 912 8 (920 + n) 32 c.stackRead.valid (by omega)
    (by change 920 + n + 32 ≤ 1264; exact fits)
  have keep (p : Val) (hit : (local32 s n).Contains p) :
      (byteView (mulEntered s).mem).cells p = (byteView (mulPrepared s).mem).cells p := by
    have out : ¬(regionSlice (frame s) 912 8).Contains p := fun here => sep p ⟨here, hit⟩
    have away := caller_outside_delta _ slot p out
    rw [e.memory, call_stack prep.stack, byteView_write64]
    exact write64_cells_outside _ _ _ _ away
  have result := read_limbs_on valid keep 0 (by change 32 ≤ 32; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using result

theorem child_input {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (lit : TableValues base s) (yes : valid (inputValue s) = true) :
    (readLimbs (byteView (mulEntered s).mem) (PointMul.X86_64.exponent (mulEntered s)).base).value = inputValue s ∧
    PointAdd.X86_64.pointAt (mulEntered s) (PointMul.X86_64.input (mulEntered s)).base = PointMul.X86_64.residues (peerPoint s) := by
  obtain ⟨_, _, key, gen, _⟩ := child_regions c place yes
  obtain ⟨k, x, y, z⟩ := staging_values c yes
  constructor
  · rw [key, show (regionSlice (frame s) 920 32).base = (local32 s 0).base from rfl,
      kept_local c place yes 0 (by decide), k, (native_gate c).words]
    exact (enter_native c).key
  · rw [gen]
    unfold PointAdd.X86_64.pointAt PointMul.X86_64.residues PointAdd.X86_64.residues
    have addr (off : Nat) :
        (regionSlice (frame s) 952 96).base + BitVec.ofNat 64 off = (local32 s (32 + off)).base := by
      change (frame s).base + 952#64 + BitVec.ofNat 64 off = (frame s).base + BitVec.ofNat 64 (920 + (32 + off))
      rw [show 920 + (32 + off) = 952 + off by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rw [show (regionSlice (frame s) 952 96).base = (local32 s 32).base from rfl, kept_local c place yes 32 (by decide), x]
    rw [show (local32 s 32).base + 32#64 = (local32 s 64).base from addr 32, kept_local c place yes 64 (by decide), y]
    rw [show (local32 s 32).base + 64#64 = (local32 s 96).base from addr 64, kept_local c place yes 96 (by decide), z]
    have peer := c.point
    unfold PointAdd.X86_64.pointAt PointAdd.X86_64.residues at peer
    change PointAdd.X86_64.pointAt (entered s) (local32 s 32).base = _ at peer
    unfold PointAdd.X86_64.pointAt at peer
    rw [show (local32 s 32).base + 32#64 = (local32 s 64).base from addr 32,
        show (local32 s 32).base + 64#64 = (local32 s 96).base from addr 64] at peer
    exact peer

theorem run_mul {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (lit : TableValues base s) (yes : valid (inputValue s) = true) :
    ∃ out events, LinkedReplay (family base) a (mulEntered s) events out ∧
      PointMul.X86_64.Result (mulEntered s) out (PointMul.reference (inputValue s) (peerPoint s)) ∧
      events.length ≤ PointMul.X86_64.instructionBound := by
  obtain ⟨key, point⟩ := child_input c place lit yes
  obtain ⟨mid, rounds, path, result, iterations, _⟩ :=
    PointMul.X86_64.execute_native (mul_child_invocation c lit place yes) (peerPoint s) point
  rw [key] at result
  exact ⟨_, _, embed_mul path, result, PointMul.X86_64.native_bound iterations⟩

theorem mul_return_pc {base : Val} {a : Authority} {s t : Cpu} {p : PointMul.Point} [Prefix s] (c : Entry base a s)
    (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t p) : t.rip = base + 184#64 :=
  r.pc.trans (enter_mul c place yes).link

theorem mul_return_stack {base : Val} {a : Authority} {s t : Cpu} {p : PointMul.Point} [Prefix s] (c : Entry base a s)
    (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t p) : t.regs.get .rsp = s.regs.get .rsp - 344#64 := by
  rw [r.stack, (enter_mul c place yes).stack, BitVec.sub_add_cancel, (prepare_mul c yes).stack]

end Crypto.Secp256k1.ECDH.X86_64
