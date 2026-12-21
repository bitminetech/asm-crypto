import Proofs.KzgVerifyCellKzgProofBatch.X86DecoderFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

variable {xs reset : Log} {j : Commitments.Journal} {log : Cells.Log}
    {tr : Validation.Trace} {route : Validation.Route}

theorem checkedKeys (accept : Contains child (Decoder ctx)) (text : Text ctx) (g : Rights ctx u)
    (pc : u.rip = ctx.place.base) (h : Validation.Keys ctx.place l v u xs j p s) :
    Flow ctx child u (xs ++ journal j) s := by
  obtain ⟨_,start,run⟩ := h.ran
  have front := screen accept text g pc start.path
  exact front.append (keys accept text front.next run)

theorem checkedCells (accept : Contains child (Decoder ctx)) (text : Text ctx) (g : Rights ctx u)
    (pc : u.rip = ctx.place.base) (h : Validation.ParsedCells ctx.place l v u xs j p reset log ys s) :
    Flow ctx child u (xs ++ journal j ++ reset ++ rows id log) s := by
  obtain ⟨_,first,path,run⟩ := h.ran
  have front := checkedKeys accept text g pc first
  have mid := front.append (.wrapper front.next path)
  exact mid.append (cells accept mid.next run)

theorem validation (accept : Contains child (Decoder ctx)) (text : Text ctx) (g : Rights ctx u)
    (pc : u.rip = ctx.place.base) (h : Validation.Run ctx.place l v u tr route s) :
    Flow ctx child u tr.events s := by
  cases h with
  | early path _ => exact screen accept text g pc path
  | keys start run =>
    have front := screen accept text g pc start.path
    exact front.append (keys accept text front.next run)
  | cells first path run =>
    have front := checkedKeys accept text g pc first
    have mid := front.append (.wrapper front.next path)
    exact mid.append (cells accept mid.next run)
  | proofs parsed path run =>
    have front := checkedCells accept text g pc parsed
    have mid := front.append (.wrapper front.next path)
    exact mid.append (proofs accept text mid.next run)


#print axioms checkedKeys
#print axioms checkedCells
#print axioms validation
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
