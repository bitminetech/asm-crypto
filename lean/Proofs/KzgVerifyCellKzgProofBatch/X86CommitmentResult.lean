import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {x : Point}

structure Validated (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (key : KZGCommitment) (s : Cpu) : Prop where
  state : RowState l v t p p.size s
  checked : (p.push key).Checked v
  points : Points l v p (byteView s.mem)
  decoded : ∃ y : Point, validateKzgG1Point key.bytes = .ok y ∧
    HasPoint (byteView s.mem) (destination l v p.keys.size) y

theorem value {args body}
    (walk : Segment (keyRow l v p) c s args body u) (h : Start (keyRow l v p) c s)
    (st : RowState l v t p p.size s) (lt : p.size < v.commitments.size) :
    VerifyBlobKzgProof.PointResult v.commitments[p.size] (keyRow l v p).output.base
      (byteView u.mem) (u.regs.get .rax) := by
  have room := st.table.room
  exact walk.decoded (proof := false) (i := p.size) (d := p.keys.size) h
    st.bind room.space p.sizes.1 room.ready st.table.data lt

theorem accepted {args body}
    (walk : Segment (keyRow l v p) c s args body u) (h : Start (keyRow l v p) c s)
    (st : RowState l v t p p.size s) (lt : p.size < v.commitments.size)
    (checked : p.Checked v) (points : Points l v p (byteView s.mem))
    (bytes : v.commitments[p.size] = key.bytes) (ok : validateKzgG1Point key.bytes = .ok x) :
    u.regs.get .rax = 0 ∧ Validated l v t p key u := by
  have raw := value walk h st lt
  rw [bytes] at raw
  obtain ⟨zero,decoded⟩ := PointRow.success (r := keyRow l v p) ok raw
  have room := st.table.room
  have valid := PointRow.make_valid room.space.valid room.ready false lt p.sizes.1
  exact ⟨zero,walk.stable (proof := false) (d := p.keys.size) h st valid,checked.push lt bytes ok,
    points.validate room lt (walk.impact h st.bind.sp),x,ok,decoded⟩

theorem rejected {args body} {e : EthLib.Cryptography.Kzg.KzgError}
    (walk : Segment (keyRow l v p) c s args body u) (h : Start (keyRow l v p) c s)
    (st : RowState l v t p p.size s) (lt : p.size < v.commitments.size)
    (bad : validateKzgG1Point v.commitments[p.size] = .error e) :
    u.regs.get .rax = 5 ∧ reference v = (13,none) :=
  ⟨PointRow.failure (r := keyRow l v p) bad (value walk h st lt),
    Prefix.rejected st.table.room.ready lt bad⟩

open Entrance.Search (Continue resumed)

theorem Validated.next (h : Validated l v t p key s) (go : Continue c l v (stack t) p key s)
    (target : canonical (c.base + 565#64) = true)
    (rights : Grants c .commitments .test (resumed p.keys key s)) :
    Here c l v t (p.push key) (resumed p.keys key s) := by
  obtain ⟨st,cur⟩ := go.nextRow h.state target rights
  refine ⟨st,cur,h.checked,?_⟩
  obtain ⟨y,good,point⟩ := h.decoded
  obtain ⟨_,_,mem,_⟩ := go.resume.effect
  rw [mem,go.toPositioned.snapshot.changes_eq,go.stack]
  have saved := h.points.push go.table.room go.lt good point
  exact saved.stack go.table.room st.table.stored.valid.count
    (go.table.room.localWrite _ 104#64 _ (by decide))

#print axioms value
#print axioms accepted
#print axioms rejected
#print axioms Validated.next
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
