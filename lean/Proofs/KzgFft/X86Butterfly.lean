import Proofs.KzgFft.ButterflyBounds
import Proofs.KzgFft.X86Record
import Proofs.KzgFft.X86Turn

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

variable {d m j : Nat}

structure Pending (c : Context) (s : Cpu) (d m j : Nat) : Prop where
  running : Running c s
  pc : s.rip = c.base + 139#64
  pair : LocatedPair c s ⟨d,m,j⟩
  root : s.regs.get .rax = BitVec.ofNat 64 (twiddle m (2^d) j)
  bound : twiddle m (2^d) j < 2^c.req.k

def compute (s : Cpu) := execute indices s
def direct (c : Context) (s : Cpu) := execute (adjust c.req.inverse) s

theorem computing (atB : At c s (.phase (.butterfly d m j))) (total : 2^c.req.k = m*(2*2^d))
    (hj : j < m*2^d) :
    Pending c (compute s) d m j ∧ c.Path s (parentTrace indices s) (compute s) ∧
      Outside c.frame.area (view s) (view (compute s)) := by
  have h := atB.running
  have r := h.active.ready
  have g : PairRegs s d m j := atB.data
  obtain ⟨hd,fit⟩ := butterfly_bounds r.layout.valid.bound total hj
  have raw := indices_correct s h.live d j m hd fit g.depth g.index g.stride
  rw [← show compute s = execute indices s from rfl] at raw
  obtain ⟨pc,mem,live,root,sp,vals,size,roots,flag,dep,mult⟩ := raw
  have path : c.Path s (parentTrace indices s) (compute s) :=
    .main (fragment_replay (fragments c.adx).indicesOK atB.pc r.code r.rights (index_grants h) live)
  have regs : Registers c (compute s) :=
    ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩
  obtain ⟨keep,out,ix,lo,hi⟩ := record_ok r.layout h.regs regs mem
  have run : Running c (compute s) := ⟨h.active.step path keep,regs,live,h.target,h.resume⟩
  refine ⟨⟨run,?_,⟨⟨⟨dep.trans g.depth,mult.trans g.stride,g.fits⟩,ix.trans g.index⟩,lo,hi⟩,root,root_lt total hj⟩,path,out⟩
  rw [pc,atB.pc,BitVec.add_assoc]
  apply congrArg (c.base + ·)
  simp only [offset]
  decide +kernel

theorem directing (a : Pending c s d m j) :
    At c (direct c s) (.args .mul ⟨d,m,j⟩) ∧ c.Path s (turnEvents c.req.inverse s) (direct c s) ∧
    (direct c s).mem = s.mem := by
  have h := a.running
  have hk := h.active.ready.layout.valid.bound
  have raw := adjust_correct s c.req.inverse _ _ (by omega) a.bound
    h.live (by rw [a.pc,BitVec.add_assoc];exact h.canonical_at 157 (by decide))
    h.regs.flag h.regs.size a.root
  rw [← show direct c s = execute (adjust c.req.inverse) s from rfl] at raw
  obtain ⟨live,mem,pc,root,sp,vals,size,roots,flag,dep,mult⟩ := raw
  have path : c.Path s (turnEvents c.req.inverse s) (direct c s) := turn_path h a.pc live
  have run : Running c (direct c s) := ⟨h.active.same path mem,
    ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩,live,h.target,h.resume⟩
  have g := a.pair
  have same (i : Nat) : localWord (direct c s) i = localWord s i := by rw [localWord,localWord,mem,sp]
  have ix := same 32
  have lo := same 40
  have hi := same 48
  have z : LocatedPair c (direct c s) ⟨d,m,j⟩ :=
    ⟨⟨⟨dep.trans g.depth,mult.trans g.stride,g.fits⟩,ix.trans g.index⟩,lo.trans g.lo,hi.trans g.hi⟩
  refine ⟨⟨run,?_,show LocatedPair _ _ _ ∧ _ from ⟨z,root⟩⟩,path,mem⟩
  rw [pc,a.pc,BitVec.add_assoc]
  apply congrArg (c.base + ·)
  simp only [offset]
  decide +kernel

#print axioms computing
#print axioms directing
end Crypto.Kzg.Fft.X86_64
