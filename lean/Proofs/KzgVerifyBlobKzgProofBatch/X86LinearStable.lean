import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearPair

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

open Crypto.Poly1305.X86_64 (execute_append)

structure Stable (s t : Cpu) : Prop where
  cfg : t.regs.get .rbx = s.regs.get .rbx
  blobs : t.regs.get .rbp = s.regs.get .rbp
  keys : t.regs.get .r12 = s.regs.get .r12
  scratch : t.regs.get .r14 = s.regs.get .r14
  out : t.regs.get .r15 = s.regs.get .r15
  count : t.regs.get .r13 = s.regs.get .r13

theorem Stable.trans {s t u : Cpu} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.cfg.trans a.cfg,
    b.blobs.trans a.blobs,
    b.keys.trans a.keys,
    b.scratch.trans a.scratch,
    b.out.trans a.out,
    b.count.trans a.count⟩

theorem frontStable (l : Linear) (s : Cpu) (live : s.ms = none) :
    Stable s (execute (fetch l) s) := by
  simp only [execute,fetch,move,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [load_word_effect,lea_word_effect,move_q]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne]

theorem backStable (s : Cpu) (live : s.ms = none) :
    Stable s (execute (store ++ arrange) s) := by
  simp only [execute,store,arrange,move,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [store_effect _ _ _ _ _ live,scale_step _ .rcx _ (by exact live) (by decide),
    add_step _ .rcx _ _ (by exact live) rfl,store_effect _ _ _ _ _ (by exact live)]
  simp (disch := exact live) only [lea_word_effect,move_q]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne,Cpu.readOperand,Value.trunc_q,
    Flags.shiftCount]

theorem launchStable (l : Linear) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Stable s (launch l p base s) := by
  have a := frontStable l s live
  have b := backStable (execute (fetch l) s) (fetched l s live).2.2.2.2.2.2.2.2
  rw [launch,ops,List.append_assoc,execute_append]
  apply (a.trans b).trans
  constructor <;> rfl

#print axioms Stable.trans
#print axioms frontStable
#print axioms backStable
#print axioms launchStable
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Crypto.Baseline (Region)
open Records (Context Events)
open X86 (Cpu)

theorem Run.stable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n : Nat}
    {s u : Cpu} {a : Batch} {trace : Trace} (h : Run ctx rom l r n a s trace u) :
    LinearArgs.Stable s u := by
  cases h with
  | mk site inputs path =>
    have head : LinearArgs.Stable s site.cpu := by
      rw [site.atCall]
      exact LinearArgs.launchStable _ _ _ _ site.start.live
    exact head.trans ⟨path.returned.saved 0,
    path.returned.saved 1,
    path.returned.saved 2,
    path.returned.saved 4,
    path.returned.saved 5,
    path.returned.saved 3⟩

#print axioms Run.stable
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
