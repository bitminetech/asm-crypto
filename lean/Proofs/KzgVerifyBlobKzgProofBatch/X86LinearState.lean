import Proofs.KzgVerifyBlobKzgProofBatch.LinearHeader
import Proofs.KzgG1Lincomb.X86Exit
import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Calculate (move shift add_step)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

open Crypto.Baseline (Region Address)
open Weights (headAddress fill store_headers work_address)
open Crypto.Kzg.G1Lincomb.X86_64 (request)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_write64)

def written (s : Cpu) :=
  (s.mem.writeSize .q (buffer s) (s.regs.get .r13)).writeSize .q
    (buffer s + 8#64) (37160#64 + (s.regs.get .r13 <<< 5))

theorem effect (l : Linear) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops l) s
    t.regs.get .rdi = points l s ∧ t.regs.get .rsi = scalars l s ∧
    t.regs.get .rdx = buffer s ∧ t.regs.get .rcx = buffer s + 8#64 ∧
    t.regs.get .r8 = dest l s ∧ t.rip = s.rip + 62#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = written s ∧ t.ms = none := by
  obtain ⟨d,p,w,n,b,pos,sp,m,ok⟩ := fetched l s live
  have result := prepared (execute (fetch l) s) ok
  simp only [d,p,w,n,b,pos,sp,m,BitVec.add_assoc] at result
  obtain ⟨a0,a1,a2,a3,a4,last,stack,health,ram⟩ := result
  rw [ops,List.append_assoc,execute_append]
  exact ⟨a0,a1,a2,a3,a4,last,stack,ram,health⟩

structure Layout (l : Linear) (r : Region) (n : Nat) (s : Cpu) : Prop where
  count : s.regs.get .r13 = BitVec.ofNat 64 n
  work : s.regs.get .r14 = r.base + 8#64
  ps : points l s = (l.request r n).points
  xs : scalars l s = (l.request r n).scalars
  msm : buffer s = headAddress r n

variable {l : Linear} {r : Region} {n : Nat} {s : Cpu}

theorem Layout.dest_eq (h : Layout l r n s) : dest l s = (l.request r n).result := by
  rw [dest,h.work,BitVec.add_assoc]
  cases l <;> rfl

theorem Layout.fill_eq (h : Layout l r n s) :
    byteView (written s) = fill r n (byteView s.mem) := by
  rw [written,h.count,h.msm,byteView_write64,byteView_write64,store_headers]

theorem Layout.args (h : Layout l r n s) (live : s.ms = none) :
    request (execute (ops l) s) n (37160 + 32*n) = l.request r n := by
  obtain ⟨a,b,c,d,e,_⟩ := effect l s live
  rw [request,a,b,c,d,e,h.ps,h.xs,h.msm,h.dest_eq,work_address r n l]
  rfl

#print axioms effect
#print axioms Layout.dest_eq
#print axioms Layout.fill_eq
#print axioms Layout.args
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
