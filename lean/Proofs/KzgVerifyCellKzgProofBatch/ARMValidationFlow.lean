import Proofs.KzgVerifyCellKzgProofBatch.ARMDecoderFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

variable {xs reset : Log} {j : Commitments.Journal} {log : Cells.Log}
    {tr : Validation.Trace} {route : Validation.Route}

theorem checkedKeys (accept : Contains child (Decoder ctx)) (g : Rights ctx u)
    (pc : u.pc = ctx.place.base) (h : Validation.Keys ctx.place l v u xs j p s) :
    Flow ctx child u (xs ++ journal j) s := by
  obtain ⟨_,start,run⟩ := h.ran
  have front := screen accept g pc start.path
  exact front.append (keys accept front.next run)

theorem checkedCells (accept : Contains child (Decoder ctx)) (g : Rights ctx u)
    (pc : u.pc = ctx.place.base) (h : Validation.ParsedCells ctx.place l v u xs j p reset log ys s) :
    Flow ctx child u (xs ++ journal j ++ reset ++ rows id log) s := by
  obtain ⟨_,first,path,run⟩ := h.ran
  have front := checkedKeys accept g pc first
  have mid := front.append (.wrapper front.next path)
  exact mid.append (cells accept mid.next run)

theorem validation (accept : Contains child (Decoder ctx)) (g : Rights ctx u)
    (pc : u.pc = ctx.place.base) (h : Validation.Run ctx.place l v u tr route s) :
    Flow ctx child u tr.events s := by
  cases h with
  | early path _ => exact screen accept g pc path
  | keys start run =>
    have front := screen accept g pc start.path
    exact front.append (keys accept front.next run)
  | cells first path run =>
    have front := checkedKeys accept g pc first
    have mid := front.append (.wrapper front.next path)
    exact mid.append (cells accept mid.next run)
  | proofs parsed path run =>
    have front := checkedCells accept g pc parsed
    have mid := front.append (.wrapper front.next path)
    exact mid.append (proofs accept mid.next run)

#print axioms checkedKeys
#print axioms checkedCells
#print axioms validation
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
