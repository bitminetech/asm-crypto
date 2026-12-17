import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.ARMExtendRun
import Proofs.KzgFk20.ARMRealize
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.ARM64 (coeff poly output table scope fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.ARM64 (nested nested_holds history_keeps history_permissions history_readable)

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp12Mul.ARM64 (view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.BlsG1Compress.ARM64 (Platform platform_of_view platform_of_abi)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def instructionBound := 29 + Crypto.Kzg.ExtendedCells.ARM64.stepBound + (bodyBound + 16)

variable {env other : Ambient rom w} {gs : Events}

def Entered.job (h : Entered rom w b s env es u) (c : Admission rom w b st s) :=
  h.gate.extension c env es.length

structure Started (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup)
    (s : State) (env : Ambient rom w) (es : Events) (t : State) : Prop where
  steps : ∃ front mid u, ∃ (c : Admission rom w b st s) (h : Entered rom w b s env front u),
    es = front ++ mid ∧ (h.job c).Ran mid t

theorem Started.resume (h : Started rom w b st s env es t) (c : Admission rom w b st s) :
    c.origin.Continued st (borrow rom w t) ∧ Images rom w b (view (borrow rom w t)) ∧
    (∀ p, (w.area rom).shared p → (view t).cells p = (view s).cells p) ∧
    (Platform s t) ∧ Allowed rom w es := by
  obtain ⟨⟨front,mid,u,d,g,rfl,run⟩⟩ := h
  have a := g.gate
  refine ⟨run.continued c a.same a.fixed a.saved,c.loaded.images t (run.image c.loaded a.same),?_,
    g.platform.trans (platform_of_abi run.result.abi),?_⟩
  · intro p hp
    apply Eq.trans (run.shared p hp (c.loaded.separate p hp))
    rcases hp with hit|⟨r,hr,hit⟩
    · exact a.fixed p hit
    · exact a.same r hr p hit
  · exact fun e he => (List.mem_append.mp he).elim (g.allowed e) (run.allowed e)

theorem start_pair (c : Admission rom w b st s) (d : Admission rom w b' st' t)
    (west : Boundary rom w b s) (east : Boundary rom w b' t) (env other : Ambient rom w) :
    ∃ x y es, Started rom w b st s env es x ∧ Started rom w b' st' t other es y ∧
      es.length ≤ 29 + Crypto.Kzg.ExtendedCells.ARM64.stepBound := by
  obtain ⟨u,p⟩ := c.enter west env
  obtain ⟨v,q⟩ := d.enter east other
  obtain ⟨same,limit⟩ := c.start.paired d.start
  rw [← same] at q
  obtain ⟨fs,x,y,left,right,bound⟩ := (p.job c).pair (q.job d)
  exact ⟨x,y,_,⟨⟨_,fs,u,c,p,rfl,left⟩⟩,⟨⟨_,fs,v,d,q,rfl,right⟩⟩,
    by rw [List.length_append];exact Nat.add_le_add limit bound⟩

def Execution (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup)
    (s : State) (env : Ambient rom w) (events : Events) (out : State) :=
  ∃ es fs t, events = es ++ fs ∧ Started rom w b st s env es t ∧
    w.FinalPath b env es.length t fs out

theorem Started.finish (h : Started rom w b st s env es u) (c : Admission rom w b st s)
    (d : Boundary rom w b s) (held : Protected rom w)
    (q : c.origin.Suffix st (borrow rom w u) t fs) :
    ∃ out, Execution rom w b st s env (es ++ fs) out ∧ Outcome rom w st s out ∧
      Allowed rom w (es ++ fs) := by
  obtain ⟨a,_,frame,plat,safe⟩ := h.resume c
  obtain ⟨out,path,last,result⟩ := realize c d held env es.length frame plat a.next.held.live q
  exact ⟨out,⟨es,fs,u,rfl,h,path⟩,result,fun e he => (List.mem_append.mp he).elim (safe e) (last e)⟩

theorem scheduled_pair (c : Admission rom w b st s) (d : Admission rom w b' st' t)
    (west : Boundary rom w b s) (east : Boundary rom w b' t)
    (held : Protected rom w) (env other : Ambient rom w)
    (same : w.req.coefficients (view s) = w.req.coefficients (view t))
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ x y es, Execution rom w b st s env es x ∧ Execution rom w b' st' t other es y ∧
      es.length ≤ instructionBound ∧ Outcome rom w st s x ∧ Outcome rom w st' t y ∧ Allowed rom w es := by
  obtain ⟨u,v,es,a,g,h⟩ := start_pair c d west east env other
  obtain ⟨left,i,_⟩ := a.resume c
  obtain ⟨right,j,_⟩ := g.resume d
  have xs : c.origin.req.coefficients (view c.origin.entry) = d.origin.req.coefficients (view d.origin.entry) :=
    (borrow_coefficients rom w s).trans (same.trans (borrow_coefficients rom w t).symm)
  obtain ⟨_,_,fs,p,q⟩ := left.pair right c.link d.link rfl i j xs link
  obtain ⟨x,l,r,k⟩ := a.finish c west held p
  obtain ⟨y,l',r',_⟩ := g.finish d east held q
  exact ⟨x,y,es ++ fs,l,l',by rw [List.length_append];exact Nat.add_le_add h p.bound,r,r',k⟩

#print axioms scheduled_pair

end Session

end Crypto.Kzg.Fk20.ARM64
