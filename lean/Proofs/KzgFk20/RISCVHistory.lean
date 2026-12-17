import Proofs.KzgFk20.RISCVRetireExtended
import Proofs.KzgFk20.RISCVRetirement
import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVRealize
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.ExtendedCells.RISCV64 (coeff poly output table scope fixedRegion constants)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.RISCV64 (nested nested_holds history_keeps history_permissions history_readable)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.SailPort

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64.SailPort

def instructionBound := 29 + Crypto.Kzg.ExtendedCells.RISCV64.stepBound + (bodyBound + 16)

structure Runtime (rom : Region → Prop) (w : Session) (s : CPU) where
  ambient : Ambient rom w
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s

variable {env : Runtime rom w s} {other : Runtime rom w t} {gs : Events} {l j : Machine}

def Entered.job (h : Entered rom w b s env.ambient env.machine l es u)
    (c : Admission rom w b st s) :=
  h.gate.extension c env.ambient es.length (env.board.of_system h.system) h.state

structure Started (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup)
    (s : CPU) (env : Runtime rom w s) (es : Events) (last : Machine) (t : CPU) : Prop where
  steps : ∃ front mid u l, ∃ (c : Admission rom w b st s)
    (h : Entered rom w b s env.ambient env.machine l front u),
    es = front ++ mid ∧ (h.job (env := env) c).Ran mid last t

theorem Started.resume (h : Started rom w b st s env es j t) (c : Admission rom w b st s) :
    c.origin.Continued st (borrow rom w t) ∧ Images rom w b (view (borrow rom w t)) ∧
    (∀ p, (w.area rom).shared p → (view t).cells p = (view s).cells p) ∧
    (∀ r, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r) ∧ Allowed rom w es ∧
    StateAgrees j t ∧ SystemRegistersAgree env.machine j := by
  obtain ⟨⟨front,mid,u,l,d,g,rfl,run⟩⟩ := h
  have a := g.gate
  refine ⟨run.continued c a.same a.fixed a.saved,c.loaded.images t (run.image c.loaded a.same),?_,
    ?_,?_,run.path.state,g.system.trans run.path.system⟩
  · intro p hp
    apply Eq.trans (run.shared p hp (c.loaded.separate p hp))
    rcases hp with hit|⟨r,hr,hit⟩
    · exact a.fixed p hit
    · exact a.same r hr p hit
  · intro r hr
    exact (run.result.fixedRegisters r (by rcases hr with rfl|rfl <;> decide)).trans (g.platform r hr)
  · exact fun e he => (List.mem_append.mp he).elim (g.allowed e) (run.allowed e)

theorem start_pair (c : Admission rom w b st s) (d : Admission rom w b' st' t)
    (west : Boundary rom w b s) (east : Boundary rom w b' t)
    (env : Runtime rom w s) (other : Runtime rom w t) :
    ∃ j k x y es, Started rom w b st s env es j x ∧ Started rom w b' st' t other es k y ∧
      es.length ≤ 29 + Crypto.Kzg.ExtendedCells.RISCV64.stepBound := by
  obtain ⟨_,u,p⟩ := c.enter west env.ambient env.board env.initial
  obtain ⟨_,v,q⟩ := d.enter east other.ambient other.board other.initial
  obtain ⟨same,limit⟩ := c.start.paired d.start
  rw [← same] at q
  obtain ⟨fs,j,k,x,y,left,right,bound⟩ := (p.job (env := env) c).pair (q.job (env := other) d)
  exact ⟨j,k,x,y,_,⟨⟨_,fs,u,_,c,p,rfl,left⟩⟩,⟨⟨_,fs,v,_,d,q,rfl,right⟩⟩,
    by rw [List.length_append];exact Nat.add_le_add limit bound⟩

open Crypto.BlsClearCofactor.RISCV64 (Retirement)

theorem Started.retirement (h : Started rom w b st s env es j t) :
    Retirement env.ambient.schedule 0 env.machine s es j t := by
  obtain ⟨⟨front,mid,u,l,d,g,rfl,run⟩⟩ := h
  apply g.path.retirement.append
  rw [Nat.zero_add]
  exact offset_retirement (tick := 0) (offset := front.length)
    (fun _ _ => rfl) run.path.path.retirement_fk

def Execution (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup)
    (s : CPU) (env : Runtime rom w s) (events : Events) (out : CPU) :=
  ∃ es fs u j last, events = es ++ fs ∧ Started rom w b st s env es j u ∧
    FinalPath env.ambient es.length j u fs last out ∧
    Retirement env.ambient.schedule 0 env.machine s events last out ∧
    StateAgrees last out ∧ SystemRegistersAgree env.machine last

theorem Started.finish (h : Started rom w b st s env es j u) (c : Admission rom w b st s)
    (d : Boundary rom w b s) (held : Protected rom w s)
    (q : c.origin.Suffix st (borrow rom w u) t fs) :
    ∃ out, Execution rom w b st s env (es ++ fs) out ∧ Outcome rom w st s out ∧
      Allowed rom w (es ++ fs) := by
  obtain ⟨_,_,frame,plat,safe,state,sys⟩ := h.resume c
  obtain ⟨last,out,path,rights,result,agree,stable⟩ :=
    realize c d held env.ambient es.length frame plat (env.board.of_system sys) state q
  exact ⟨out,⟨es,fs,u,j,last,rfl,h,path,h.retirement.append (by rw [Nat.zero_add]; exact path.retirement),agree,sys.trans stable⟩,result,
    fun e he => (List.mem_append.mp he).elim (safe e) (rights e)⟩

theorem scheduled_pair (c : Admission rom w b st s) (d : Admission rom w b' st' t)
    (west : Boundary rom w b s) (east : Boundary rom w b' t)
    (held : Protected rom w s) (kept : Protected rom w t)
    (env : Runtime rom w s) (other : Runtime rom w t)
    (same : w.req.coefficients (view s) = w.req.coefficients (view t)) :
    ∃ x y es, Execution rom w b st s env es x ∧ Execution rom w b' st' t other es y ∧
      es.length ≤ instructionBound ∧ Outcome rom w st s x ∧ Outcome rom w st' t y ∧ Allowed rom w es := by
  obtain ⟨_,_,u,v,es,a,g,h⟩ := start_pair c d west east env other
  obtain ⟨left,i,_⟩ := a.resume c
  obtain ⟨right,j,_⟩ := g.resume d
  have xs : c.origin.req.coefficients (view c.origin.entry) = d.origin.req.coefficients (view d.origin.entry) :=
    (borrow_coefficients rom w s).trans (same.trans (borrow_coefficients rom w t).symm)
  obtain ⟨_,_,fs,p,q⟩ := left.pair right c.link d.link rfl i j xs
  obtain ⟨x,l,r,k⟩ := a.finish c west held p
  obtain ⟨y,l',r',_⟩ := g.finish d east kept q
  exact ⟨x,y,es ++ fs,l,l',by rw [List.length_append];exact Nat.add_le_add h p.bound,r,r',k⟩

#print axioms scheduled_pair

end Session

end Crypto.Kzg.Fk20.RISCV64
