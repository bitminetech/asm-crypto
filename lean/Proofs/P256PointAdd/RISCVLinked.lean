import Proofs.Ed25519ScalarMul.RISCV64Sail
import Proofs.RISCV64.Generated.SailEd25519ScalarAddDecode
import Proofs.RISCV64.Generated.SailSecp256k1ModSubDecode
import Proofs.P256PointAdd.RISCVInvocation
import Proofs.P256PointAdd.RISCVSail
import Proofs.P256PointLoad.RISCVImagesSail

namespace Crypto.P256.PointAdd.RISCV64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants DataGrants callerEnter callerLeave)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength decodeSequence instructionAt fetchBytes)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open LeanRV64D

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

abbrev PolyOp := Crypto.Poly1305.RISCV64.Op
abbrev AesOp := Crypto.AES128CTR.RISCV64.Op

inductive Routine where
  | parent
  | field (kind : FieldOp)

def Routine.bytes : Routine → List (Array UInt8)
  | .parent => image
  | .field kind => fieldImage kind

def Routine.address (base : Addr) : Routine → Addr
  | .parent => base
  | .field kind => base + BitVec.ofInt 64 (target kind)

private theorem decode_core {bytes : Array UInt8} {op : PolyOp}
    (same : Crypto.Poly1305.RISCV64.decodeChunk bytes = some op) :
    Crypto.AES128CTR.RISCV64.decodeChunk bytes = some (.core op) := by
  simp [Crypto.AES128CTR.RISCV64.decodeChunk, same]

private theorem project_core (w : Nat) (ast : instruction) (op : PolyOp)
    (projected : polyInstruction (w, ast) = some op) :
    aesInstruction (w, ast) = some (.core op) := by
  unfold aesInstruction
  split
  all_goals first
    | (rw [projected]; rfl)
    | (rename_i shape
       change ast = _ at shape
       subst ast
       change (none : Option PolyOp) = some op at projected
       cases projected)

theorem Routine.verified (r : Routine) : Crypto.P256.ModAdd.RISCV64.Linked.CheckedSailImage r.bytes := by
  cases r with
  | field k =>
    cases k with
    | mul =>
      refine ⟨by decide +kernel, ?_⟩
      intro m profile idx fit
      obtain ⟨w, ast, op, actual, projected, decoded⟩ :=
        Crypto.Ed25519.ScalarMul.RISCV64.sail_certificate m idx profile fit
      exact ⟨w, ast, .core op, actual, project_core w ast op projected, decode_core decoded⟩
    | add =>
      refine ⟨by decide +kernel, ?_⟩
      intro m profile idx fit
      apply ed25519scalaraddDecodeAtStarts m profile idx
      rw [← Option.some.inj ed25519scalaraddDecodeStartsComplete]
      exact List.mem_range.mpr fit
    | sub =>
      refine ⟨by decide +kernel, ?_⟩
      intro m profile idx fit
      apply secp256k1modsubDecodeAtStarts m profile idx
      rw [← Option.some.inj secp256k1modsubDecodeStartsComplete]
      exact List.mem_range.mpr fit
  | parent =>
    refine ⟨by decide +kernel, ?_⟩
    intro m profile idx fit
    have index : idx ∈ checkedP256PointAddStarts := by
      rw [← Option.some.inj p256pointaddDecodeStartsComplete, List.mem_range]
      exact fit
    obtain ⟨w, ast, op, actual, projected, decoded⟩ := p256pointaddDecodeAtStarts m profile idx index
    exact ⟨w, ast, .core op, actual, project_core w ast op projected, decode_core decoded⟩

private theorem replay_decoder :
    decodeSequence Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.Op.width (byteLength image) 0 image =
      (Crypto.Poly1305.RISCV64.decoded image).map (List.map (fun p => (p.1, Crypto.AES128CTR.RISCV64.Op.core p.2))) := by
  decide +kernel

private theorem find_core (ops : List (Nat × PolyOp)) (off : Nat) :
    (ops.map (fun p => (p.1, Crypto.AES128CTR.RISCV64.Op.core p.2))).find? (fun entry => entry.1 == off) =
      (ops.find? (fun entry => entry.1 == off)).map (fun p => (p.1, Crypto.AES128CTR.RISCV64.Op.core p.2)) := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, List.find?_cons]
    split <;> simp [ih]

private theorem replay_decode_at (off : Nat) :
    Crypto.P256.ModAdd.RISCV64.Linked.decodeAt image off =
      (Crypto.Poly1305.RISCV64.decodeAt image off).map Crypto.AES128CTR.RISCV64.Op.core := by
  unfold Crypto.P256.ModAdd.RISCV64.Linked.decodeAt Crypto.Poly1305.RISCV64.decodeAt
  rw [replay_decoder]
  unfold instructionAt
  cases Crypto.Poly1305.RISCV64.decoded image with
  | none => rfl
  | some ops =>
    change ((ops.map (fun p => (p.1, Crypto.AES128CTR.RISCV64.Op.core p.2))).find?
      (fun entry => entry.1 == off)).bind (fun entry => some entry.2) =
        ((ops.find? (fun entry => entry.1 == off)).bind (fun entry => some entry.2)).map
          Crypto.AES128CTR.RISCV64.Op.core
    rw [find_core]
    cases ops.find? (fun entry => entry.1 == off) <;> rfl

private theorem replay_fetch {base : Addr} {s : CPU} {op : PolyOp}
    (fetched : Crypto.Poly1305.RISCV64.fetch image base s = some op) :
    Crypto.P256.ModAdd.RISCV64.Linked.fetch image base s = some (.core op) := by
  unfold Crypto.Poly1305.RISCV64.fetch at fetched
  unfold Crypto.P256.ModAdd.RISCV64.Linked.fetch
  rw [replay_decode_at]
  cases found : Crypto.Poly1305.RISCV64.decodeAt image (s.pc - base).toNat with
  | none => rw [found] at fetched; cases fetched
  | some atSite =>
    rw [found] at fetched
    change Crypto.Poly1305.RISCV64.decodeChunk
      (fetchBytes (fun p => UInt8.ofBitVec (s.mem.read8 p)) s.pc atSite.width) = some op at fetched
    exact decode_core fetched

theorem lift_parent {base : Addr} {s t : CPU} {ops} {events}
    (path : Crypto.Poly1305.RISCV64.Replay image base s ops events t) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay image base s events t := by
  induction path with
  | nil => exact .nil _
  | step fetch grants _ ih => exact .step (replay_fetch fetch) grants ih

inductive Native (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Native base s [] s
  | segment {r : Routine} {s t : CPU} {events}
      (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay r.bytes (r.address base) s events t) :
      Native base s events t
  | append {s middle t : CPU} {first last}
      (before : Native base s first middle) (after : Native base middle last t) :
      Native base s (first ++ last) t

theorem parent_linked {base : Addr} {s t : CPU} {ops} {events}
    (path : Crypto.Poly1305.RISCV64.Replay image base s ops events t) : Native base s events t :=
  .segment (r := .parent) (lift_parent path)

theorem arithmetic_linked {base : Addr} {s t : CPU} {indices}
    (path : CallSequence base indices s t) : ∃ events, Native base s events t := by
  induction path with
  | nil => exact ⟨[], .nil _⟩
  | @cons i _ _ _ _ _ _ _ _ _ _ parent leaf _ _ _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, (parent_linked parent).append ((Native.segment (base := base) (r := .field (operation i).kind) leaf).append rest)⟩

theorem execute_linked_with_frame_grants {base : Addr} (s : CPU) (firstPoint secondPoint : Point Montgomery)
    (start : s.pc = base) (code : loaded image base s) (exec : CodeGrants image base s)
    (save : DataGrants (enterCode ++ setup) s)
    (copyInGrant : DataGrants inputCopies (openFrame s))
    (inputGeometry : InputGeometry s)
    (work : Resources base (loadPoint s))
    (firstX : values (loadPoint s) 0 = firstPoint.x.raw.val)
    (firstY : values (loadPoint s) 1 = firstPoint.y.raw.val)
    (firstZ : values (loadPoint s) 2 = firstPoint.z.raw.val)
    (secondX : values (loadPoint s) 3 = secondPoint.x.raw.val)
    (secondY : values (loadPoint s) 4 = secondPoint.y.raw.val)
    (secondZ : values (loadPoint s) 5 = secondPoint.z.raw.val)
    (b : values (loadPoint s) 14 = coefficient.raw.val)
    (output : ∀ t, CallSequence base (List.finRange 43) (loadPoint s) t →
      DataGrants outputCopies t ∧ DataGrants leaveCode (storePoint t) ∧
      (source copyOut t).Valid ∧ (destination copyOut t).Valid ∧
      (destination copyOut t).Disjoint (source copyOut t)) :
    ∃ out events, Native base s events out ∧ out.reg 2#5 = s.reg 2#5 ∧
      pointAt out (s.reg 12#5) =
        ⟨(reference firstPoint secondPoint).x.raw.val, (reference firstPoint secondPoint).y.raw.val, (reference firstPoint secondPoint).z.raw.val⟩ := by
  obtain ⟨t, saveEvents, copyEvents, writeEvents, restoreEvents, opened, copied, ran, wrote, ret, stack, value⟩ :=
    execute_with_frame_grants s firstPoint secondPoint start code exec save copyInGrant inputGeometry work firstX firstY firstZ secondX secondY secondZ b output
  obtain ⟨_, body⟩ := arithmetic_linked ran
  exact ⟨closeFrame (storePoint t), _, (parent_linked opened).append ((parent_linked copied).append
    (body.append ((parent_linked wrote).append (parent_linked ret)))), stack, value⟩

end Crypto.P256.PointAdd.RISCV64
