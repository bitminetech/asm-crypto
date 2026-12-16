import Proofs.KzgQuotientInDomain.X86DomainResult

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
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


open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c d : Context} {s t u v : Cpu}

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
  rw [start_effect _ h.live]
  exact ⟨r.stack,r.dest,r.point,r.poly,r.value,r.roots,r.factors⟩

theorem ReturnedDomain.grants (h : ReturnedDomain c s) : DataGrants c.auth start s := by
  rw [start_bytes]
  refine ⟨⟨[⟨true,counter s,8⟩],?_,?_⟩,trivial⟩
  · simp [counter,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  simp only [List.mem_singleton,forall_eq,if_true]
  rw [h.regs.counter_eq]
  rintro _ ⟨j,hj,rfl⟩
  have z := space h.active.ready.layout
  exact h.active.ready.write _ (.inl (z.inside _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)))

theorem ReturnedDomain.begin (h : ReturnedDomain c s) (i : Inputs c) :
    c.Path s (seedEvents s) (seeded s) ∧ Seed c (seeded s) := by
  have a := h.active.ready
  have l := a.layout
  have regs := h.registers

  have live : (seeded s).ms = none := by rw [seeded,start_effect _ h.live];exact h.live
  have path : c.Path s (seedEvents s) (seeded s) :=
    Walk.main (fragment_replay (fragments c.adx).startOK h.pc a.code a.rights h.grants live)
  have eq : view (seeded s) = (view s).write64 (counter s) 0 := by
    rw [seeded,start_effect _ h.live];exact Crypto.X86_64.byteView_write64 _ _ _
  have only : Outside (cell c.entry) (view s) (view (seeded s)) := by
    rw [eq,h.regs.counter_eq]
    exact tick_outside l _ _
  have g := space l
  have unchanged := Preserved.stack (r := c.req) only g.inside g.saved
  have active := h.active.step path unchanged
  refine ⟨path,⟨⟨active,regs,live,i.mulCode,i.target,i.resume⟩,?_,tick_index h.regs regs 0 eq⟩,?_,
    h.generated.keep l.valid ?_,i.valid⟩
  · rw [seeded,start_effect _ h.live]
    change s.rip + 9#64 = _
    rw [h.pc,Context.resumePC,BitVec.add_assoc]
    rfl
  · intro p hp
    exact (only p (mt (g.inside p) (l.apart p (.inl hp)))).trans (h.shared p hp)
  · intro p hp
    exact only p (mt (g.inside p) (l.apart p (.inr (.inl (l.valid.rootPart p hp)))))

end Crypto.Kzg.QuotientInDomain.X86_64
