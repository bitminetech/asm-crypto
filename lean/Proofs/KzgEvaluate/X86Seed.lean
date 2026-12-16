import Proofs.KzgEvaluate.Search
import Proofs.KzgEvaluate.X86DomainResult

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c d : Context} {s t u v : Cpu}

open Crypto.Kzg.QuotientInDomain (Generated)
def scanAt : Nat := 55

structure ScanSeed (c : Context) (s : Cpu) : Prop where
  atStart : AtIndex c s 0 scanAt
  shared : ∀ q, c.req.shared q → (view s).cells q = (view c.entry).cells q
  roots : Generated c.req.roots (view s)
  valid : c.req.Canonical (view c.entry)

structure Inputs (c : Context) : Prop where
  valid : c.req.Canonical (view c.entry)
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true

def seeded (s : Cpu) := execute start s
def seedEvents (s : Cpu) := parentTrace start s

theorem ReturnedDomain.registers (h : ReturnedDomain c s) : Registers c.entry (seeded s) := by
  have r := h.regs
  unfold seeded
  have z := (start_effect _ h.live).1
  constructor <;> rw [z,Regs.get_set_ne _ _ _ _ (by decide)]
  all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly | exact r.roots |
    exact r.factors | exact r.inverse

theorem ReturnedDomain.grants (h : ReturnedDomain c s) : DataGrants c.auth start s := by
  have code : start = [BatchInverse.X86_64.zeroStatus,Crypto.Poly1305.X86_64.saveWord .rsp 32 .rax 5] := by decide +kernel
  rw [code]
  refine ⟨⟨[],rfl,by simp⟩,⟨[⟨true,counter s,8⟩],?_,?_⟩,trivial⟩
  · rw [BatchInverse.X86_64.zero_status_step _ h.live]
    simp (config := {decide := true}) [Crypto.Poly1305.X86_64.saveWord,Regs.get_set_ne,counter,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  simp only [List.mem_singleton,forall_eq,if_true]
  rw [h.regs.counter_eq]
  rintro _ ⟨j,hj,rfl⟩
  have z := space h.active.ready.layout
  exact h.active.ready.write _ (.inl (z.inside _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)))

theorem ReturnedDomain.begin (h : ReturnedDomain c s) (i : Inputs c) :
    c.Path s (seedEvents s) (seeded s) ∧ ScanSeed c (seeded s) := by
  have a := h.active.ready
  have l := a.layout
  have regs := h.registers

  have live : (seeded s).ms = none := (start_effect _ h.live).2.2.2
  have path : c.Path s (seedEvents s) (seeded s) :=
    Walk.main (fragment_replay (fragments c.adx).startOK h.pc a.code a.rights h.grants live)
  have eq : view (seeded s) = (view s).write64 (counter s) 0 := by
    unfold view seeded
    rw [(start_effect _ h.live).2.2.1];exact Crypto.X86_64.byteView_write64 _ _ _
  have only : Outside (cell c.entry) (view s) (view (seeded s)) := by
    rw [eq,h.regs.counter_eq]
    exact tick_outside l _ _
  have g := space l
  have unchanged := Preserved.stack (r := c.req) only g.inside g.saved
  have active := h.active.step path unchanged
  refine ⟨path,⟨⟨active,regs,live,i.mulCode,i.target,i.resume⟩,?_,tick_index h.regs regs 0 eq⟩,?_,
    Generated.keep (r := c.req) h.generated l.valid ?_,i.valid⟩
  · rw [seeded,(start_effect _ h.live).2.1]
    rw [h.pc,Context.resumePC,BitVec.add_assoc]
    rfl
  · intro p hp
    exact (only p (mt (g.inside p) (l.apart p (.inl hp)))).trans (h.shared p hp)
  · intro p hp
    exact only p (mt (g.inside p) (l.apart p (.inr (.inl (l.valid.rootPart p hp)))))

end Crypto.Kzg.Evaluate.X86_64
