import Proofs.P256ECDH.RISCVRejected
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.P256.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad (bytesAt output_bytes)
open Crypto.P256.PointLoad.RISCV64 (Native FullPath Resources clipped OrdinaryReturn inputAt outputAt borrowScope)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restore_replay restricted_read8 restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open EthLib.Base.ByteOrder (toLE toLE_inj)

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

private theorem unclip {base : Addr} {c : Resources base} {s t actual : CPU} {events}
    (path : Native (clipped c) s events t) (h : s = view (borrowScope base c.cpu) actual) :
    ∃ out, FullPath base actual events out ∧ t = view (borrowScope base c.cpu) out ∧
      ∀ p, ¬(borrowScope base c.cpu).exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.empty _,h,fun _ _ => rfl⟩
  | @segment i s t events geometry run =>
    obtain ⟨out,ran,see,frame⟩ := restore_replay run actual h
    exact ⟨out,.segment ran,see,frame⟩
  | append _ _ first last =>
    obtain ⟨mid,a,hm,fa⟩ := first h
    obtain ⟨out,b,ho,fb⟩ := last hm
    exact ⟨out,.append a b,ho,fun p hp => (fb p hp).trans (fa p hp)⟩

private theorem split_bytes {n m : Nat} {a c : Vector UInt8 n} {b d : Vector UInt8 m}
    (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have eq := congrArg Vector.toList h
  rw [Vector.toList_append,Vector.toList_append] at eq
  obtain ⟨ac,bd⟩ := List.append_inj eq (by simp)
  exact ⟨Vector.toList_inj.mp ac, Vector.toList_inj.mp bd⟩

theorem coordinates_of_encoding (s : CPU) (p : BitVec 64) (q : PointMul.Point)
    (bytes : output_bytes s.mem p = PointMul.encode q) :
    PointAdd.RISCV64.pointAt s p = PointAdd.RISCV64.residues q := by
  unfold output_bytes PointMul.encode PointAdd.encode at bytes
  dsimp only at bytes
  obtain ⟨ab,z⟩ := split_bytes bytes
  obtain ⟨x,y⟩ := split_bytes ab
  have eq (w : Crypto.P256.ModAdd.Words) (v : EthLib.Cryptography.Secp256r1.Montgomery)
      (same : toLE 32 w.value = toLE 32 v.raw.val) : w.value = v.raw.val :=
    toLE_inj w.value_lt (Nat.lt_trans v.lt (by decide +kernel)) same
  unfold PointAdd.RISCV64.pointAt PointAdd.RISCV64.residues
  change PointAdd.Point.mk (readLimbs s.mem p).value (readLimbs s.mem (p + 32#64)).value
    (readLimbs s.mem (p + 64#64)).value = _
  rw [eq (readLimbs s.mem p) q.x x, eq (readLimbs s.mem (p + 32#64)) q.y y,
    eq (readLimbs s.mem (p + 64#64)) q.z z]

theorem clipped_key {base : Addr} (c : Resources base) :
    initialKey (clipped c).cpu = initialKey c.cpu := by
  change initialKey (view (borrowScope base c.cpu) c.cpu) = _
  simp only [initialKey,bytesAt,AES128GHASH.RV64.octets,view_mem,restricted_read8]
  rfl

structure LoadedPeer (base : Addr) (cpu out : CPU) : Prop where
  pc : out.pc = cpu.reg 1
  stack : out.reg 2 = cpu.reg 2
  restored : ∀ i : Fin 13, out.reg (frameSlot i.val).register = cpu.reg (frameSlot i.val).register
  frame : ∀ p, ¬(borrowScope base cpu).exclusive p → out.mem.cells p = cpu.mem.cells p
  value : match basePoint (initialKey cpu) with
    | none => out.reg 10 = 5#64
    | some q => out.reg 10 = 0#64 ∧
        PointAdd.RISCV64.pointAt out (outputAt cpu).base = PointAdd.RISCV64.residues q

theorem restore_peer {base : Addr} (c : Resources (loadBase base)) {out : CPU} {events}
    (native : Native (clipped c) (clipped c).cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    ∃ final, Replay (imagesAt base) c.cpu events final ∧ LoadedPeer (loadBase base) c.cpu final := by
  obtain ⟨final,path,h,frame⟩ := unclip (actual := c.cpu) native rfl
  subst out
  obtain ⟨body,r⟩ := result.frame
  refine ⟨final,embed_load path,⟨r.pc,r.stack,r.restored,frame,?_⟩⟩
  have value := result.functional
  change (match PointLoad.reference (initialKey (clipped c).cpu) with
    | none => final.reg 10 = 5#64
    | some b => final.reg 10 = 0#64 ∧
        output_bytes (view (borrowScope _ c.cpu) final).mem (outputAt c.cpu).base = b) at value
  rw [clipped_key,load_eq] at value
  cases h : basePoint (initialKey c.cpu) with
  | none => rw [h] at value; exact value
  | some q =>
    rw [h] at value
    simp only [Option.map_some] at value
    refine ⟨value.1,coordinates_of_encoding _ _ _ ?_⟩
    simpa only [output_bytes,readLimbs,view_mem,restricted_read64] using value.2

end Crypto.P256.ECDH.RISCV64
