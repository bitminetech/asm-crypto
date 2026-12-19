import Proofs.KzgTrustedSetupOfBytes.X86Bump
import Proofs.KzgTrustedSetupOfBytes.X86Arithmetic
import Proofs.KzgFrMul.X86SignedLow

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd readQ addRR)
def argsPC : Series → Nat
  | .lagrange => 109
  | .monomial => 163
  | .second => 219


open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.BlsG1Neg.X86_64 (wrapper_form)

theorem indexed (s : Cpu) (d : Val) (live : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .r13, index := some .rsi, disp := d},8⟩ s =
      {s with regs := s.regs.set .rsi (s.regs.get .r13 + s.regs.get .rsi + d),
              rip := s.rip + 8#64} := by
  simp [X86.step,Cpu.stopped,live,Ea.offset,Scale.toVal,Cpu.setReg,Cpu.setRip,Value.writeView]

def argsOps (c : Series) : List Instr :=
  [⟨.imulr .q .rsi (.reg (match c with | .lagrange => .rsi | _ => .r15))
      (some (BitVec.ofNat 64 c.stride)),7⟩,
   match c with
   | .lagrange => ⟨.bin .add .q (.reg .rsi) (.reg .r13),3⟩
   | _ => ⟨.lea .q .rsi {base := some .r13, index := some .rsi, disp := BitVec.ofNat 64 c.bias},8⟩,
   ⟨.imulr .q .rdi (.reg .r15) (some (BitVec.ofNat 64 c.width)),4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r14),3⟩]

theorem args_checked (fast : Bool) (c : Series) : located fast (argsPC c) (argsOps c) = true := by
  cases fast <;> cases c <;> decide +kernel

theorem args_form (c : Series) : ∀ i ∈ argsOps c, Arithmetic i ∧ ∀ u, localAccesses u i = some [] := by
  intro i h
  cases c <;> simp only [argsOps,List.mem_cons,List.not_mem_nil,or_false] at h
  all_goals rcases h with rfl | rfl | rfl | rfl
  all_goals refine ⟨?_,fun u => rfl⟩
  all_goals first | exact .multiply _ _ _ _ | exact .plain (wrapper_form (by decide +kernel))

def destination (c : Series) (s : Cpu) :=
  s.regs.get .r13 + (match c with | .lagrange => s.regs.get .rsi | _ => s.regs.get .r15) *
    BitVec.ofNat 64 c.stride + BitVec.ofNat 64 c.bias

def arguments (c : Series) (s : Cpu) := execute (argsOps c) s

theorem args_effect (c : Series) (s : Cpu) (live : s.ms = none) :
    let t := arguments c s
    let src := s.regs.get .r15 * BitVec.ofNat 64 c.width + s.regs.get .r14
    t.regs.get .rdi = src ∧ t.regs.get .rsi = destination c s ∧
    t.rip = s.rip + BitVec.ofNat 64 (callPC c - argsPC c) ∧ t.mem = s.mem ∧ t.ms = none ∧
    ∀ r, r ≠ .rsi → r ≠ .rdi → t.regs.get r = s.regs.get r := by
  cases c <;> simp only [arguments,argsOps,execute,List.foldl_cons,List.foldl_nil]
  all_goals
    rw [step_imulr .q .rsi _ _ live (by decide) rfl]
    first | rw [addRR _ .rsi _ _ (by exact live)] | rw [indexed _ _ (by exact live)]
    rw [step_imulr .q .rdi _ _ (by exact live) (by decide) rfl,addRR _ _ _ _ (by exact live)]
    simp (config := {decide := true}) [destination,callPC,argsPC,Series.stride,Series.width,Series.bias,
      live,Cpu.readOperand,Cpu.getReg,
      Value.trunc_q,Value.writeView_q,Regs.get_set_same,Regs.get_set_ne,
      imul_low,BitVec.add_assoc]
    try refine ⟨BitVec.add_comm _ _,?_⟩
    intro r a b
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b]

theorem args_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu} (c : Series)
    (pc : s.rip = base + BitVec.ofNat 64 (argsPC c)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth) :
    LinkedReplay (arithmeticFamily fast base) auth s (log (argsOps c) s.rip) (arguments c s) :=
  arithmetic_linked (args_checked fast c) pc image code (args_form c) (args_effect c s live).2.2.2.2.1

#print axioms indexed
#print axioms args_checked
#print axioms args_form
#print axioms args_effect
#print axioms args_linked

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
