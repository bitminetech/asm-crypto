import Proofs.KzgVerifyCellKzgProofBatch.X86ProofHere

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

structure Visit (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu)
    (test args : List Event) (body : List Event) (u : Cpu) : Prop where
  invoke : Invoke c l v t p ys ps s
  length : test.length = 3
  guardPath : Path c s test (tested .proofs s)
  segment : Segment (row l v ps.length) c (tested .proofs s) args body u

theorem Invoke.paired {w z : Cpu}
    (h : Invoke c l v t p ys ps s) (g : Invoke c l v w p ys ps z)
    (same : stack t = stack w) :
    ∃ test args body u y, List.length body ≤ instructionBound c.adx ∧
      Visit c l v t p ys ps s test args body u ∧
      Visit c l v w p ys ps z test args body y := by
  have sp := congrArg Crypto.BlsMillerLoop.Stack.body same
  obtain ⟨log,left,right,len⟩ := h.here.cursor.paired g.here.cursor
    (h.here.state.bind.sp.trans (sp.trans g.here.state.bind.sp.symm))
  have eq := h.here.test.1.bind.sp.trans (sp.trans g.here.test.1.bind.sp.symm)
  obtain ⟨args,body,u,y,bound,l,r⟩ := h.start.pair
    h.valid g.start eq h.site g.site (h.input.trans g.input.symm)
  exact ⟨_,_,_,_,_,bound,⟨h,len,left,l⟩,⟨g,len,right,r⟩⟩

theorem Visit.keep {test args body} (h : Visit c l v t p ys ps s test args body u) :
    Entrance.Arrays.Keep s u :=
  h.invoke.here.cursor.frame.1.trans (h.segment.saved h.invoke.start)

theorem Visit.state {test args body} (h : Visit c l v t p ys ps s test args body u) :
    RowState l v t p ps.length u :=
  h.segment.stable (proof := true) (d := 0) h.invoke.start h.invoke.here.test.1 h.invoke.valid

theorem Visit.value {test args body} (h : Visit c l v t p ys ps s test args body u) :
    VerifyBlobKzgProof.PointResult
      (v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm))
      (row l v ps.length).output.base (byteView u.mem) (u.regs.get .rax) := by
  have eq := PointRow.input_bytes h.invoke.here.test.1.table.data
    h.invoke.here.state.table.room.ready true h.invoke.lt 0
  have result := h.segment.value h.invoke.start h.invoke.valid h.invoke.away
  rw [ProofRows.row,eq] at result
  exact result

theorem Visit.success {test args body} {x : VerifyBlobKzgProofBatch.Point}
    (h : Visit c l v t p ys ps s test args body u)
    (bytes : v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm) = y.bytes)
    (good : validateKzgG1Point y.bytes = .ok x) :
    u.regs.get .rax = 0 ∧ Checked l v p ys (ps ++ [y]) (byteView u.mem) := by
  have result := h.value
  rw [bytes] at result
  obtain ⟨zero,point⟩ := PointRow.success (r := row l v ps.length) good result
  have st := h.invoke.here.test.1
  exact ⟨zero,h.invoke.here.test.2.push st.table.room h.invoke.lt
    (h.segment.impact h.invoke.start st.bind.sp) bytes good point⟩

theorem Visit.failure {test args body} {e : EthLib.Cryptography.Kzg.KzgError}
    (h : Visit c l v t p ys ps s test args body u)
    (bad : validateKzgG1Point
      (v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm)) = .error e) :
    u.regs.get .rax = 5 ∧ reference v = (14,none) :=
  ⟨PointRow.failure (r := row l v ps.length) bad h.value,
    h.invoke.here.data.rejected h.invoke.here.state.table.room.ready h.invoke.lt bad⟩

#print axioms Invoke.paired
#print axioms Visit.keep
#print axioms Visit.state
#print axioms Visit.value
#print axioms Visit.success
#print axioms Visit.failure
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
