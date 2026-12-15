import Proofs.P256ECDH.X86LoadResources
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.P256.ECDH.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad (bytesAt output_bytes)
open Crypto.P256.PointLoad.X86_64 (Resources clipped OrdinaryReturn inputAt outputAt borrowScope widen_serial clipped_subset)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE toLE_inj)

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

private theorem split_bytes {n m : Nat} {a c : Vector UInt8 n} {b d : Vector UInt8 m}
    (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have eq := congrArg Vector.toList h
  rw [Vector.toList_append,Vector.toList_append] at eq
  obtain ⟨ac,bd⟩ := List.append_inj eq (by simp)
  exact ⟨Vector.toList_inj.mp ac, Vector.toList_inj.mp bd⟩

theorem coordinates_of_encoding (s : Cpu) (p : BitVec 64) (q : PointMul.Point)
    (bytes : output_bytes (byteView s.mem) p = PointMul.encode q) :
    PointAdd.X86_64.pointAt s p = PointAdd.X86_64.residues q := by
  unfold output_bytes PointMul.encode PointAdd.encode at bytes
  dsimp only at bytes
  obtain ⟨ab,z⟩ := split_bytes bytes
  obtain ⟨x,y⟩ := split_bytes ab
  have eq (w : Crypto.P256.ModAdd.Words) (v : EthLib.Cryptography.Secp256r1.Montgomery)
      (same : toLE 32 w.value = toLE 32 v.raw.val) : w.value = v.raw.val :=
    toLE_inj w.value_lt (Nat.lt_trans v.lt (by decide +kernel)) same
  unfold PointAdd.X86_64.pointAt PointAdd.X86_64.residues
  change PointAdd.Point.mk (readLimbs (byteView s.mem) p).value (readLimbs (byteView s.mem) (p + 32#64)).value
    (readLimbs (byteView s.mem) (p + 64#64)).value = _
  rw [eq (readLimbs (byteView s.mem) p) q.x x, eq (readLimbs (byteView s.mem) (p + 32#64)) q.y y,
    eq (readLimbs (byteView s.mem) (p + 64#64)) q.z z]


structure LoadedPeer (base : Val) (cpu out : Cpu) : Prop where
  pc : out.rip = cpu.mem.readSize .q (cpu.regs.get .rsp)
  stack : out.regs.get .rsp = cpu.regs.get .rsp + 8#64
  restored : ∀ i : Fin 6, out.regs.get (savedReg i) = cpu.regs.get (savedReg i)
  live : out.ms = none
  frame : ∀ p, ¬(borrowScope base cpu).exclusive p → out.mem.read p = cpu.mem.read p
  value : match basePoint (initialKey cpu) with
    | none => out.regs.get .rax = 5#64
    | some q => out.regs.get .rax = 0#64 ∧
        PointAdd.X86_64.pointAt out (outputAt cpu).base = PointAdd.X86_64.residues q

theorem restore_peer {base : Val} (c : Resources (loadBase base)) {out : Cpu} {events}
    (run : LinkedReplay (PointLoad.X86_64.family (loadBase base)) (clipped c).authority c.cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    LinkedReplay (family base) c.authority c.cpu events out ∧ LoadedPeer (loadBase base) c.cpu out := by
  obtain ⟨body,r⟩ := result.frame
  refine ⟨embed_load (widen_serial (clipped_subset c) run),r.pc,r.stack,r.restored,r.live,
    fun p hp => run.keeps_unwritable p (fun w => hp ((clipped c).permissions.write _ w)),?_⟩
  have h := result.functional
  change (match PointLoad.reference (initialKey c.cpu) with
    | none => out.regs.get .rax = 5#64
    | some v => out.regs.get .rax = 0#64 ∧ output_bytes (byteView out.mem) (outputAt c.cpu).base = v) at h
  rw [load_eq] at h
  cases hp : basePoint (initialKey c.cpu) with
  | none => rw [hp] at h; exact h
  | some q =>
    rw [hp] at h
    dsimp only [Option.map] at h
    exact ⟨h.1,coordinates_of_encoding _ _ _ h.2⟩

theorem key_same {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s) (e : LoadStarted base s u) :
    initialKey u = initialKey s := by
  unfold initialKey
  rw [e.peer]
  have eq : AES128GHASH.RV64.octets (byteView u.mem) (s.regs.get .rdi) 65 =
      AES128GHASH.RV64.octets (byteView s.mem) (s.regs.get .rdi) 65 := by
    unfold AES128GHASH.RV64.octets
    apply List.map_congr_left
    intro i hi
    have h := Crypto.ARM64.Imported.caller_region_contains_offset (peerInput s) c.peerRead.valid i
      (List.mem_range.mp hi)
    have held := start_outside c e _ (fun hit => c.framePeer _ ⟨hit,h⟩)
    exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ held)
  simp only [PointLoad.bytesAt,eq]

end Crypto.P256.ECDH.X86_64
