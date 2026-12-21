import Proofs.KzgRecoverCellsAndKzgProofs.X86GapControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.X86_64 (byteView byteView_read64)

def Stable (s t : Cpu) : Prop :=
  bank t = bank s ∧ t.ms = s.ms

def Keep (s t : Cpu) := Stable s t ∧ t.mem = s.mem ∧ t.regs.get .rdx = s.regs.get .rdx ∧ t.regs.get .r8 = s.regs.get .r8

def slot (s : Cpu) := s.regs.get .rbp + (s.regs.get .rcx * 8#64)
def move (b : Block) (s : Cpu) := execute (code b) s
def blockLog (b : Block) (s : Cpu) := rangeEvents (code b) s
def hit (s : Cpu) := ((byteView s.mem).read64 (slot s)).toNat = (s.regs.get .rdx).toNat
instance (s : Cpu) : Decidable (hit s) := by unfold hit; infer_instance

private theorem eqFlags (a b : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,BitVec.sub_eq_iff_eq_add,BitVec.toNat_inj]

theorem effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 25#64) = true) :
    let t := move .find s
    Keep s t ∧ t.regs.get .rcx = s.regs.get .rcx ∧
    t.rip = s.rip + (if hit s then 25#64 else 7#64) := by
  simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
  have cmp : X86.step ⟨.bin .cmp .q (.mem {base := some .rbp,index := some .rcx,scale := .s8})
      (.reg .rdx),5⟩ s =
      {s with rip := s.rip + 5#64,flags := Flags.sub .q (s.mem.readSize .q (slot s)) (s.regs.get .rdx) s.flags} := by
    simp (config := {decide := true}) [X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
      Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,slot,Ea.addr,Ea.offset,Scale.toVal]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp (config := {decide := true}) [Keep,Stable,bank,hit,eqFlags,← byteView_read64,BitVec.add_assoc]
  all_goals split <;> rfl

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
