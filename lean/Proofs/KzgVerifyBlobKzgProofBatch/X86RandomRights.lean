import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomSerial

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash
open Crypto.Baseline (BorrowScope Authority Address)
open X86
open Crypto.X86_64.SHA (protectedBytes borrowScope)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.CellChallenge.X86_64 (recordSHA)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Baseline (KeepsBorrowed)

variable {base : Val} {s t : Cpu} {msg : Crypto.Reference.ByteList}
    {auth : Authority} {es : List Crypto.X86_64.SHA.Event} {sc : BorrowScope}

theorem Hash.rights (h : Hash base s t msg auth es) (g : ScopedAuthority sc auth) :
    (∀ p, protectedBytes base s msg.size p → sc.protected p) ∧
    (∀ p, (borrowScope base s msg.size).exclusive p → sc.exclusive p) := by
  have valid := h.entry.memory
  have write : ∀ p, (borrowScope base s msg.size).exclusive p → sc.exclusive p := by
    rintro p (dest | frame)
    · exact g.write p (valid.digestWrite p dest)
    · exact g.write p (valid.frameWrite p frame)
  refine ⟨?_,write⟩
  rintro p (((input | code) | owned) | slot)
  · exact g.read p (valid.inputRead p input)
  · exact g.read p (valid.imageRead p code)
  · exact .inr (write p owned)
  · exact g.read p (h.entry.slotRead p slot).1

theorem Hash.access (h : Hash base s t msg auth es) (g : ScopedAuthority sc auth) :
    Permits sc (es.map recordSHA) := by
  have grant := h.rights g
  obtain ⟨_,_,_,allowed⟩ := schedule h (EncodeArgs.stationary sc) grant.1 grant.2 0 s.mem (fun _ _ => rfl)
  intro event member
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
  exact allowed e he

#print axioms Hash.rights
#print axioms Hash.access
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash
