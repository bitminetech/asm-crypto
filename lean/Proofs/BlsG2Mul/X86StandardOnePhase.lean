import Proofs.BlsG1Mul.X86OneCopy
import Proofs.BlsG2Mul.X86StandardLatch

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne CopyFacts copy_one)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

inductive InitSite where | start | round | finish deriving DecidableEq
namespace InitSite
def pos : InitSite → Bool → Nat
  | .start, false => 26 | .start, true => 132
  | .round, false => 344 | .round, true => 457
  | .finish, false => 755 | .finish, true => 868
def dst (k : InitSite) : Val := if k = .start then 0 else 288
def slot (k : InitSite) (second : Bool) : Val := k.dst + if second then 96 else 0
def width (k : InitSite) (second : Bool) : Nat := if k = .start then (if second then 5 else 4) else 8
def oneLiteral (base : Val) := base + 52024#64
def oneSetup (k : InitSite) (second : Bool) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofNat 64 (52024-(k.pos second+7))},7⟩,
   ⟨.lea .q .rdx (fromReg .rsp (k.slot second)),k.width second⟩]
def onePhase (k : InitSite) (second : Bool) : List Instr := k.oneSetup second ++ copyOne 6

theorem one_images (k : InitSite) (second : Bool) :
    checkFragment (k.pos second) (k.onePhase second) = true := by
  cases k <;> cases second <;> decide +kernel

theorem one_setup (base : Val) (s : Cpu) (k : InitSite) (second : Bool) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (k.pos second)) :
    let t := execute (k.oneSetup second) s
    t.regs.get .rcx = oneLiteral base ∧
    t.regs.get .rdx = s.regs.get .rsp + (k.slot second) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip+BitVec.ofNat 64 (7+k.width second) ∧ t.mem = s.mem ∧ t.ms = none := by
  cases k <;> cases second <;>
    simp (config := {decide := true}) [oneSetup,pos,slot,dst,width,oneLiteral,execute,lea_reg,step,Op.lockIllegal,Operand.locked,
      Cpu.stopped,live,Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,Value.writeView_q,Regs.get_set_ne,
      Regs.get_set_same,pc,BitVec.add_assoc,fromReg,Scale.toVal] <;> bv_omega

theorem one_materialized (base : Val) (s : Cpu) (k : InitSite) (second : Bool) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (k.pos second))
    (poolValid : (⟨oneLiteral base,48⟩ : Region).Valid)
    (dstValid : (pointRegion (s.regs.get .rsp + (k.slot second))).Valid)
    (apart : (pointRegion (s.regs.get .rsp + (k.slot second))).Disjoint ⟨oneLiteral base,48⟩) :
    CopyFacts (execute (k.oneSetup second) s) (execute (k.onePhase second) s) 6 := by
  have setup := one_setup base s k second live pc
  have pv : (⟨(execute (k.oneSetup second) s).regs.get .rcx,48⟩ : Region).Valid := by rw [setup.1]; exact poolValid
  have dv : (pointRegion ((execute (k.oneSetup second) s).regs.get .rdx)).Valid := by rw [setup.2.1]; exact dstValid
  have ap : (pointRegion ((execute (k.oneSetup second) s).regs.get .rdx)).Disjoint
      ⟨(execute (k.oneSetup second) s).regs.get .rcx,48⟩ := by rw [setup.1,setup.2.1]; exact apart
  have result := copy_one (execute (k.oneSetup second) s) setup.2.2.2.2.2 pv dv ap 6 (by decide)
  simpa [onePhase,Crypto.Poly1305.X86_64.execute_append] using result

#print axioms one_images
#print axioms one_setup
#print axioms one_materialized
end InitSite
end Crypto.BlsG2Mul.Standard.X86_64
