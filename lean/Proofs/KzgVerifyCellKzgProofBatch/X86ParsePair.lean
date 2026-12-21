import Proofs.KzgVerifyCellKzgProofBatch.X86ParseEnter
import Proofs.KzgVerifyCellKzgProofBatch.ParseResult

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {k m : Nat}

private theorem read_bytes (m : Mem) (p : Val) :
    inputVector (n := 64) m p = Crypto.ChaCha20.readBytes (byteView m) p 2048 := by
  rfl

private theorem saved_input (s : Cpu) (a link : Val) (r : Crypto.Baseline.Region)
    (valid : (⟨a,8⟩ : Crypto.Baseline.Region).Valid) (src : r.Valid) (size : r.bytes = 2048)
    (away : (⟨a,8⟩ : Crypto.Baseline.Region).Disjoint r) :
    inputVector (n := 64) (s.mem.writeSize .q a link) r.base =
    inputVector (n := 64) s.mem r.base := by
  apply Vector.ext
  intro i hi
  simp only [inputVector,Vector.getElem_ofFn]
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset r src i
  have kept := Crypto.BlsPairingCheck.outside_store (byteView s.mem) link valid _
    (fun q => away _ ⟨q,hit (by rw [size]; exact hi)⟩)
  rw [← Crypto.X86_64.byteView_write64] at kept
  exact congrArg UInt8.ofBitVec (Prod.mk.inj (Option.some.inj kept)).2

theorem Start.bytes (h : Start c l v u s k m) (ok : Ready v)
    (data : l.Contents v (byteView s.mem)) (lt : k < v.commitments.size) :
    inputVector (n := 64) (child c s).mem (make l v k).source.base =
      v.cells[k]'(lt.trans_eq ok.cells.symm) := by
  rw [h.enter.2.2,← CellRow.input_bytes data ok lt]
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid h.space.room)
      (by change 3688 + 8 ≤ 3944; decide)
  have good := CellRow.make_valid h.space.valid ok lt
  refine (saved_input s (stack u).child _ _ valid good.slice.1 rfl ?_).trans (read_bytes _ _)
  exact fun p hit => h.space.inputs .cells p ⟨Stack.link_in h.space.room p hit.1,
    h.space.valid.cells.inside p (good.slice.2 p hit.2)⟩

theorem Start.answer (h : Start c l v u s k m) (ok : Ready v)
    (data : l.Contents v (byteView s.mem)) (lt : k < v.commitments.size)
    (site : ParserGrant (target c.base) (child c s) c.auth) {z : Cpu} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    z.rip = c.base + 615#64 ∧
    CellRow.Parsed (make l v k) (v.cells[k]'(lt.trans_eq ok.cells.symm)) (byteView z.mem) (z.regs.get .rax) := by
  let p := h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site
  have eq : inputs p = fields (v.cells[k]'(lt.trans_eq ok.cells.symm)) := by
    unfold p
    rw [h.enter.1.inputs _ site,h.bytes ok data lt]
  have dest : outputArea p.cpu p.n = (make l v k).poly := by
    change outputArea (child c s) 64 = _
    unfold outputArea
    rw [h.enter.1.output]
    rfl
  refine ⟨done.returned.trans h.enter.1.link,done.status.trans (congrArg BlobToPoly.status eq),?_⟩
  intro j hj
  have written : outputs p = writtenPrefix (fields (v.cells[k]'(lt.trans_eq ok.cells.symm))) :=
    congrArg writtenPrefix eq
  rw [← written] at hj ⊢
  rw [← dest]
  exact done.output.filled j hj

theorem Start.pair (h : Start c l v u s k m) (g : Start c l v w t k m)
    (ok : Ready v) (lt : k < v.commitments.size) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (left : l.Contents v (byteView s.mem)) (right : l.Contents v (byteView t.mem))
    (site : ParserGrant (target c.base) (child c s) c.auth) (other : ParserGrant (target c.base) (child c t) c.auth) :
    ∃ args body x y, List.length args = (Entrance.Rows.args .cells).length + 1 ∧
      Path c s args (child c s) ∧ Path c t args (child c t) ∧
      SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) x body ∧
      SerialResult (g.enter.1.invoke (CellRow.make_valid g.space.valid ok lt) other) y body := by
  have top : (stack u).child = (stack w).child := by
    have b := h.bindings.sp.symm.trans (sp.trans g.bindings.sp)
    exact congrArg (fun p => p - 8#64) b
  have same := (h.bytes ok left lt).trans (g.bytes ok right lt).symm
  obtain ⟨args,first,second,len⟩ := h.body.paired g.body sp
  obtain ⟨x,y,body,a,b⟩ := h.enter.1.pair g.enter.1 (CellRow.make_valid h.space.valid ok lt)
    site other (h.enter.2.1.trans (top.trans g.enter.2.1.symm)) same
  exact ⟨args,body,x,y,len,first,second,a,b⟩

#print axioms Start.bytes
#print axioms Start.answer
#print axioms Start.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse
