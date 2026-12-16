import Proofs.KzgFft.ButterflyBounds
import Proofs.KzgFft.RISCVTurn

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

variable {d m j : Nat}

structure Pending (c : Context) (s : CPU) (d m j : Nat) : Prop where
  running : Running c s
  pc : s.pc = c.base + 102#64
  pair : LocatedPair c s ⟨d,m,j⟩
  root : s.reg 29#5 = BitVec.ofNat 64 (twiddle m (2^d) j)
  bound : twiddle m (2^d) j < 2^c.req.k

def compute (s : CPU) := runCode indices s
def direct (c : Context) (s : CPU) := runCode (adjust c.req.inverse) s

theorem computing (atB : At c s (.phase (.butterfly d m j))) (total : 2^c.req.k = m*(2*2^d))
    (hj : j < m*2^d) :
    Pending c (compute s) d m j ∧ c.Path s (observations indices s) (compute s) ∧
      Outside c.frame.area (view s) (view (compute s)) := by
  have h := atB.running
  have r := h.active.ready
  have g : PairRegs s d m j := atB.data
  obtain ⟨hd,fit⟩ := butterfly_bounds r.layout.valid.bound total hj
  have raw := indices_correct s d j m hd fit g.depth g.index g.stride
  rw [← show compute s = runCode indices s from rfl] at raw
  obtain ⟨mem,pc,lo,hi,root,sp,_,vals,size,roots,flag,dep,mult,ix,_⟩ := raw
  have path : c.Path s (observations indices s) (compute s) :=
    Linked.fragment_replay (main_checked c.base fragments.indicesOK) atB.pc r.code r.exec (by rw [indices_bytes]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have regs : Registers c (compute s) :=
    ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩
  have out : Outside c.frame.area (view s) (view (compute s)) := by
    unfold view;rw [mem];exact fun _ _ => rfl
  have run : Running c (compute s) := ⟨h.active.same path mem,regs⟩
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
    h.regs.flag h.regs.size a.root
  rw [← show direct c s = runCode (adjust c.req.inverse) s from rfl] at raw
  obtain ⟨mem,pc,root,sp,_,vals,size,roots,flag,dep,mult,ix,lo,hi,_⟩ := raw
  have path : c.Path s (turnEvents c.req.inverse s) (direct c s) := turn_path h a.pc True.intro
  have run : Running c (direct c s) := ⟨h.active.same path mem,
    ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩⟩
  have g := a.pair
  have z : LocatedPair c (direct c s) ⟨d,m,j⟩ :=
    ⟨⟨⟨dep.trans g.depth,mult.trans g.stride,g.fits⟩,ix.trans g.index⟩,lo.trans g.lo,hi.trans g.hi⟩
  refine ⟨⟨run,?_,show LocatedPair _ _ _ ∧ _ from ⟨z,root⟩⟩,path,mem⟩
  rw [pc,a.pc,BitVec.add_assoc]
  apply congrArg (c.base + ·)
  simp only [offset]
  decide +kernel

#print axioms computing
#print axioms directing
end Crypto.Kzg.Fft.RISCV64
