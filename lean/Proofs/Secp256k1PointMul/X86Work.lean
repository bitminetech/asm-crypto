import Proofs.Secp256k1PointMul.X86Child
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open PointMulImage.X86_64 (addTarget doubleTarget)

set_option maxRecDepth 19500
set_option maxHeartbeats 11500000

def workspace (s : Cpu) : Region := stackRegion (s.regs.get .rsp + 288#64) 856

def tableAt (base : Val) : Region := ⟨base + 0x1108#64, 304⟩

structure Work (base : Val) (a : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  aligned : (s.regs.get .rsp).toNat % 16 = 0
  readable : Readable a (workspace s)
  writable : Writable a (workspace s)
  table : Readable a (tableAt base)
  apart : (workspace s).Disjoint (tableAt base)
  readonly : ∀ p, (tableAt base).Contains p → ¬a.writable p
  primeWord : (readLimbs (byteView s.mem) (tableAt base).base).value = PointAdd.prime
  inverseWord : (s.mem.readSize .q ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs (byteView s.mem) ((tableAt base).base + 272#64)).value = PointAdd.coefficient.raw.val
  code : ∀ i, loaded ((family base).bytes i) ((family base).address i) s
  executable : ∀ i, CodeAuthority ((family base).bytes i) ((family base).address i) a
  addr : ∀ n : Nat, n ≤ 0x1238 → canonical (base + BitVec.ofNat 64 n) = true

private theorem workspace_base (s : Cpu) : (workspace s).base = s.regs.get .rsp - 568#64 := by
  change s.regs.get .rsp + 288#64 - 856#64 = _
  bv_omega

theorem slot (s : Cpu) (off width : Nat) :
    regionSlice (workspace s) off width = ⟨s.regs.get .rsp - 568#64 + BitVec.ofNat 64 off, width⟩ := by
  unfold regionSlice
  rw [workspace_base]

theorem read_slot {base : Val} {a : Authority} {s : Cpu} (w : Work base a s) (off width : Nat)
    (fits : off + width ≤ 856) : Readable a (regionSlice (workspace s) off width) :=
  ⟨regionSlice_valid _ _ _ w.readable.valid fits, fun p hit =>
    w.readable.grant p (regionSlice_inside _ _ _ w.readable.valid fits p hit)⟩

theorem write_slot {base : Val} {a : Authority} {s : Cpu} (w : Work base a s) (off width : Nat)
    (fits : off + width ≤ 856) : Writable a (regionSlice (workspace s) off width) :=
  ⟨regionSlice_valid _ _ _ w.writable.valid fits, fun p hit =>
    w.writable.grant p (regionSlice_inside _ _ _ w.writable.valid fits p hit)⟩

end Crypto.Secp256k1.PointMul.X86_64
