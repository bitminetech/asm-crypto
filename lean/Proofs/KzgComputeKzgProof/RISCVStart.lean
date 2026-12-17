import Proofs.KzgComputeKzgProof.RISCVMove
import Proofs.KzgComputeKzgProof.RISCVStable
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.FrInverse.RISCV64 (framed)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (CPU Access Width)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)

variable {base : Addr} {s u : CPU} {size : Nat}
    {c : Invocation rom base s size}

def opening (s : CPU) : Trace := observations enterFragment s

structure Entered (c : Invocation rom base s size) (env : Environment rom base s size) (last : Machine) (u : CPU) : Prop where
  run : Step env 0 env.machine s (opening s) last u
  idle : Idle c u
  same : OutputSame c u
  resume : Resume s s u
  site : u.pc = base + (if size < required then 166#64 else 52#64)
  setup : u.reg 9#5 = s.reg 10#5
  input : u.reg 18#5 = s.reg 11#5
  z : u.reg 19#5 = s.reg 12#5
  work : u.reg 20#5 = s.reg 13#5
  output : u.reg 21#5 = s.reg 14#5
  y : u.reg 22#5 = s.reg 15#5

theorem Invocation.starting (c : Invocation rom base s size) (env : Environment rom base s size) :
    ∃ last out, Entered c env last out := by
  let u := runCode (enterCode ++ [capacityBranch]) s

  obtain ⟨last,out,path,same,grants⟩ := move c env 0 env.board env.initial (fun _ _ => rfl) c.first c.first_access
  obtain ⟨site,sp,mem,settings,arg,z,work,dest,y,gp,tp⟩ := c.start
  have regs (r : Crypto.RISCV64.Reg) : out.reg r = u.reg r := by unfold CPU.reg; rw [← same.registers]
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      out.mem.cells p = (framed 0 s).mem.cells p := (same.memory p hit).symm.trans (congrArg (·.cells p) mem)
  have read (p : Address) (hit : (scope rom base s size).protected p) : out.mem.canRead p 1 = true := by
    have got := grants (.read p .byte) (by
      intro i hi
      change i < 1 at hi
      rw [show i = 0 by omega]
      simpa using hit) (by simpa [Access.permitted,Width.bytes,Nat.mod_one] using c.readable p hit)
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using got
  have write (p : Address) (hit : (scope rom base s size).exclusive p) : out.mem.canWrite p 1 = true := by
    have got := grants (.write p .byte) (by
      intro i hi
      change i < 1 at hi
      rw [show i = 0 by omega]
      simpa using (show (scope rom base s size).protected p from .inr hit))
      (by simpa [Access.permitted,Width.bytes,Nat.mod_one] using c.writable p hit)
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using got
  refine ⟨last,out,path,⟨?_,read,write⟩,?_,⟨(regs _).trans sp,(regs _).trans gp,(regs _).trans tp⟩,
    same.pc.symm.trans site,(regs _).trans settings,(regs _).trans arg,(regs _).trans z,(regs _).trans work,(regs _).trans dest,(regs _).trans y⟩

  · exact ⟨fun p hit => (eq p (.inl hit)).trans
      (c.outside (fun st => c.mapping.apart p hit (.inl st))),
      fun p hit => eq p (.inr (.inl (c.local_inside p (saves_inside c p hit))))⟩
  · exact fun p hit => (eq p (.inr (.inr (.inr hit)))).trans
      (c.outside (fun st => hit.elim (fun a => c.mapping.stackOutput p ⟨st,a⟩) (fun a => c.mapping.stackAnswer p ⟨st,a⟩)))

#print axioms Invocation.starting

end Crypto.Kzg.ComputeKzgProof.RISCV64
