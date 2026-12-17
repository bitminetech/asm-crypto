import Proofs.KzgG1Lincomb.RISCVEqual
import Proofs.KzgProofImpl.RISCVSession
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.RISCV64 (Addr MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64 restricted_read restricted_write)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Evaluate.RISCV64 (restrictedCPU owned_cells)
open Crypto.Kzg.Evaluate.RISCV64.DomainSerial (Flags)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (canExec_cells_eq)
variable {es fs gs : List (List Access)} {m n : Machine} {mem : Arm64.Memory} {a : Edge}

variable {j : Session c} {k' : Session d} {b : BorrowScope} {base : Addr}
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call)

def evalEnv (x : Evaluate.RISCV64.Caller base) (map : RegionMap j (Evaluate.RISCV64.sc x.cpu)) (k : Nat) :
    x.Environment := ⟨map.shift k,fun i => j.event (k + i),map.permitted k⟩

def hitEnv (x : QuotientInDomain.RISCV64.Caller base) (map : RegionMap j (QuotientInDomain.RISCV64.sc x.cpu)) (k : Nat) :
    x.Environment := ⟨map.shift k,fun i => j.event (k + i),map.permitted k⟩

inductive History (j : Session c) : Events → Machine → CPU → Prop where
  | start : History j [] j.machine j.cpu
  | localPath {es m u fs n t} (before : History j es m u)
      (path : SailRun c.base j.schedule es.length m u fs n t) :
      History j (es ++ fs) n t
  | evaluate {base es fs n t} (x : Evaluate.RISCV64.Caller base)
      (before : History j es x.machine x.cpu) (map : RegionMap j (Evaluate.RISCV64.sc x.cpu))
      (run : ScheduledFlags.EvaluateRun.EndAt x (evalEnv x map es.length) fs t n) :
      History j (es ++ fs) n t
  | hit {base es fs n t} (x : QuotientInDomain.RISCV64.Caller base)
      (before : History j es x.machine x.cpu) (map : RegionMap j (QuotientInDomain.RISCV64.sc x.cpu))
      (run : ScheduledFlags.QuotientInDomainRun.EndAt x (hitEnv x map es.length) fs t n) :
      History j (es ++ fs) n t
  | domain {base es fs n t} (x : Call base) (env : Domain.Qualified.RISCV64.Environment base x.cpu)
      (before : History j es env.machine x.cpu) (map : RegionMap j (Domain.Qualified.RISCV64.scope base x.cpu))
      (schedule : env.schedule = map.shift es.length) (event : env.event = fun i => j.event (es.length + i))
      (run : QuotientInDomain.RISCV64.DomainSerial.Through x env fs t n) :
      History j (es ++ fs) n t

  | linear {es fs m n u t} (entry : CPU) (pc : u.pc = entry.pc) (before : History j es m u)
      (run : G1Lincomb.RISCV64.SailRun entry j.schedule es.length m u fs n t) :
      History j (es ++ fs) n t

structure Reached (j : Session c) (es : Events) (u v : CPU) (m : Machine) (mem : Arm64.Memory) : Prop where
  path : History j es m {u with mem := mem}
  allowed : Allowed j es
  held : Rel j u v mem
  state : StateAgrees m {u with mem := mem}
  system : SystemRegistersAgree j.machine m
  platform : ∀ i, i = 3#5 ∨ i = 4#5 → u.reg i = j.cpu.reg i

def Progress (j : Session c) (es : Events) (u : CPU) := ∃ v m mem, Reached j es u v m mem

theorem Allowed.append (h : Allowed j es) (g : Allowed j fs) : Allowed j (es ++ fs) :=
  fun e he => (List.mem_append.mp he).elim (h e) (g e)

theorem Progress.start (j : Session c) : Progress j [] c.entry := by
  have eq : {c.entry with mem := j.cpu.mem} = j.cpu := by rw [j.seen];rfl
  exact ⟨j.cpu,j.machine,j.cpu.mem,(by rw [eq];exact History.start),
    (by intro e he;cases he),⟨j.seen,(by rw [eq];exact BorrowAgreement.refl _ _),fun _ _ => rfl⟩,
    (by rw [eq];exact j.state),(fun _ _ => rfl),by rw [j.seen];intros;rfl⟩

/-- The final local segment exposes the actual Sail run after the linked calls. -/
def Returned (j : Session c) (events : Events) (n : Machine) (t : CPU) :=
  ∃ body tail m u, events = body ++ tail ∧ History j body m u ∧
    SailRun c.base j.schedule body.length m u tail n t

def Finished (j : Session c) (events : Events) (u : CPU) :=
  ∃ v n mem, Reached j events u v n mem ∧ Returned j events n {u with mem := mem}

theorem Reached.finish (h : Reached j es s v m mem) (p : c.Path s fs u) : Finished j (es ++ fs) u := by
  have rights : Allowed j fs := by
    rw [h.held.seen] at p
    exact p.borrowed_accesses (restricted_scope j.area v.mem)
  obtain ⟨serial,q,eq,frame⟩ := restore_replay p v h.held.seen
  have code (p) (hp : codeBytes c.entry p) : j.area.protected p := .inl (.inr (j.held p hp))
  obtain ⟨out,path,same⟩ := q.scheduled j.schedule es.length h.held.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i k hk => code _ ⟨i,k,Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨fin,sail,done,stable⟩ := scheduled_transfer_preserves_system c.entry path h.held.actual.code
    h.held.actual.place code j.ram rights (j.board.of_system h.system) h.state
  have outEq : {u with mem := out.mem} = out := by
    rw [eq]
    change ({pc := serial.pc,regs := serial.regs,mem := out.mem} : CPU) = out
    rw [same.pc,same.registers]
  refine ⟨serial,fin,out.mem,⟨?_,h.allowed.append rights,⟨eq,?_,?_⟩,?_,h.system.trans stable,?_⟩,?_⟩
  · rw [outEq];exact .localPath h.path sail
  · rw [outEq];exact same
  · intro p hp
    exact (frame p (fun x => j.separate p x hp)).trans (h.held.shared p hp)
  · rw [outEq];exact done
  · intro i hi
    have reg : v.reg i = s.reg i := by rw [h.held.seen];rfl
    rw [eq]
    exact (replay_platform c.entry v serial q h.held.image.code i hi).trans (reg.trans (h.platform i hi))

  · rw [outEq]
    exact ⟨es,fs,_,_,rfl,h.path,sail⟩

theorem Progress.finish (h : Progress j es s) (p : c.Path s fs u) : Finished j (es ++ fs) u := by
  obtain ⟨_,_,_,a⟩ := h
  exact a.finish p

theorem Reached.append (h : Reached j es s v m mem) (p : c.Path s fs u) : Progress j (es ++ fs) u := by
  obtain ⟨w,n,b,result,_⟩ := h.finish p
  exact ⟨w,n,b,result⟩

theorem Progress.append (h : Progress j es s) (p : c.Path s fs u) : Progress j (es ++ fs) u := by
  obtain ⟨_,_,_,a⟩ := h
  exact a.append p

#print axioms Progress.append

end Crypto.Kzg.ProofImpl.RISCV64
