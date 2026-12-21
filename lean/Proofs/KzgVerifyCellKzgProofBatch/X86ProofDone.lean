import Proofs.KzgVerifyCellKzgProofBatch.X86ProofLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.BlsMillerLoop (Stack)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

structure Completed (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) : Prop where
  state : RowState l v t p ps.length s
  data : Checked l v p ys ps (byteView s.mem)
  count : ps.length = v.commitments.size
  parsed : Parsed v p.rows.toArray ys.toArray ps.toArray
  pc : s.rip = c.base + BitVec.ofNat 64 (site .proofs).stop
  image : Installed c s
  live : s.ms = none

structure Invalid (c : Context) (v : Input) (t s : Cpu) : Prop where
  ref : reference v = (14,none)
  code : s.regs.get .rax = 14
  pc : s.rip = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore)
  sp : s.regs.get .rsp = (stack t).body
  image : Installed c s
  live : s.ms = none

variable {first : Cpu} {j : Log} {r : Trace}

theorem success (h : Run c l v t p ys first j (some ps) s) :
    Completed c l v t p ys ps s ∧ Entrance.Arrays.Keep first s := by
  cases h with
  | @complete rs ps s log u prev done exit =>
    obtain ⟨path,rfl⟩ := exit
    have here : Here c l v t p ys ps s := prev.here
    obtain ⟨count,parsed,pc⟩ := here.done (Nat.not_lt.mpr done.ge)
    have after := here.cursor.frame.1
    exact ⟨⟨here.test.1,here.test.2,count,parsed,pc,
      path.keeps_code c.text here.cursor.image,
      after.2.2.2.2.2.2.2.trans here.cursor.live⟩,(keep prev).trans after⟩

theorem Step.error (h : Step c l v t p ys ps s r none u) : Invalid c v t u := by
  cases h with
  | bad visit fail run err =>
    obtain ⟨code,pc,sp,mem,live⟩ := fail.effect
    exact ⟨err,code,pc,sp.trans visit.state.bind.sp,Entrance.Blocks.sameImage fail.gate.image mem,live⟩

theorem failure (h : Run c l v t p ys first j none s) : Invalid c v t s := by
  cases h with
  | error _ last => exact Step.error last

theorem Completed.equation (h : Completed c l v t p ys ps s) :
    ∃ result, reference v = (0,some result) ∧
      VerifyCellKzgProofBatch.equation v.setup p.keys p.places
        (v.indices.map Crypto.Reference.KzgCellIndices.indexValue).toArray ys.toArray ps.toArray = .ok result := by
  simpa only [List.toList_toArray,Table.Prefix.keys,Table.Prefix.places] using h.parsed.pairing

#print axioms success
#print axioms failure
#print axioms Completed.equation
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
