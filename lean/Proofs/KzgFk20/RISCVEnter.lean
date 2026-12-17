import Proofs.KzgFk20.RISCVSailTransfer
import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVGate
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
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.HMACSHA256.RISCV64 (within_scope)

structure Boundary (rom : Region → Prop) (w : Session) (b : Bool) (s : CPU) : Prop where
  separate : ∀ p, (w.area rom).shared p → ¬(w.area rom).exclusive p

  code : Crypto.RISCV64.Linked.Loaded (imagesAt s.pc) s.mem
  place : ∀ r : Unit, ChunkCodePlacement ((imagesAt s.pc).bytes r) ((imagesAt s.pc).address r) s.mem
  held : ∀ p, codeBytes s p → (w.area rom).protected p

structure Entered (rom : Region → Prop) (w : Session) (b : Bool) (s : CPU) (env : Ambient rom w)
    (j l : Machine) (events : Events) (u : CPU) : Prop where
  path : SailRun w.base env.schedule 0 j s events l u
  allowed : Allowed rom w events
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → u.reg r = s.reg r
  gate : AtGate rom w b s u
  state : StateAgrees l u
  system : SystemRegistersAgree j l

theorem Admission.enter (c : Admission rom w b st s) (d : Boundary rom w b s)
    (env : Ambient rom w) {j : Machine} (board : ScalarBoard j) (initial : StateAgrees j s) :
    ∃ l u, Entered rom w b s env j l (w.startEvents (borrow rom w s)) u := by
  have p := c.opened.path

  have allowed := p.borrowed_accesses (restricted_scope (w.area rom) s.mem)
  obtain ⟨full,q,seen,outside⟩ := restore_replay (scope := w.area rom) p s rfl
  have pc : s.pc = w.base := c.start.site
  rw [← pc] at q
  obtain ⟨u,path,same⟩ := q.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (allowed i hi a ha)) (fun i k hk => d.held _ ⟨i,k,by omega,rfl⟩)
  obtain ⟨last,sail,state,sys⟩ := scheduled_transfer_preserves_system s path d.code d.place d.held
    env.ram allowed board initial
  have regs (r) : u.reg r = full.reg r := by simp only [CPU.reg,same.registers]
  refine ⟨last,u,pc ▸ sail,allowed,fun i hi => (regs i).trans (replay_platform s s full q d.code i hi),
    c.atGate ?_ ?_,state,sys⟩
  · rw [seen]
    refine ⟨same.pc.symm,regs _,regs,trivial,?_⟩
    intro ptr hp
    have cell : full.mem.cells ptr = u.mem.cells ptr := same.memory ptr hp
    change (restrictMem (w.area rom) u.mem).cells ptr = (restrictMem (w.area rom) full.mem).cells ptr
    simp only [restrictMem,cell]
  · exact fun ptr hp => (same.memory ptr (.inl hp)).symm.trans (outside ptr (d.separate ptr hp))

#print axioms Admission.enter

end Session

end Crypto.Kzg.Fk20.RISCV64
