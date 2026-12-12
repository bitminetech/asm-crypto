import Proofs.KzgBlobToPoly.X86Resources

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Baseline

structure Cursor {base : Val} (c : Invocation base) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = base + 26#64
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  output : s.regs.get .rbx = c.cpu.regs.get .rdx
  input : s.regs.get .rbp = c.cpu.regs.get .rdi
  count : s.regs.get .r12 = BitVec.ofNat 64 c.n
  index : s.regs.get .r13 = BitVec.ofNat 64 i

theorem initialized {base : Val} (c : Invocation base) : Cursor c (entered c.cpu) 0 := by
  have fields := enter_fields c.cpu c.live
  exact ⟨fields.rip.trans (congrArg (· + 26#64) c.pc), fields.live.trans c.live, fields.stack,
    fields.output, fields.input, fields.count.trans ((count_stable c).trans c.count), fields.index⟩

def callState (base : Val) (s : Cpu) := enteredChild base (arguments (tested s))

def preparationTrace (s : Cpu) : List Event :=
  wrapperEvents testIndex s ++ argumentEvents (tested s) ++
    [((arguments (tested s)).rip, call, [⟨true, (arguments (tested s)).regs.get .rsp - 8#64, 8⟩])]

structure Prepared {base : Val} (c : Invocation base) (s out : Cpu) (i : Nat) : Prop where
  point : AtParser c out i
  path : LinkedReplay (family base) c.authority s (preparationTrace s) out
  resources : ParserResources c out
  memory : out.mem = s.mem.writeSize .q (c.cpu.regs.get .rsp - 64#64) (continueAt base)
  reg : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), out.regs.get r = s.regs.get r

private theorem shift_offset (i : Nat) :
    BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 5) = BitVec.ofNat 64 32 by decide +kernel,
    ← BitVec.ofNat_mul, Nat.mul_comm]

theorem prepare {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (cursor : Cursor c s i) (inside : i < c.n) (res : ParserResources c s) :
    Prepared c s (callState base s) i := by
  have target : canonical (base + 61#64) = true := canonical_site c .wrapper 61 (by decide +kernel)
  have branchAddress : s.rip + 35#64 = base + 61#64 := by rw [cursor.pc, BitVec.add_assoc]; rfl
  have fields := test_effect s cursor.live (branchAddress.symm ▸ target)
  have next := test_pc cursor.pc cursor.live cursor.index cursor.count (Nat.le_of_lt inside) c.count_fits target
  rw [if_pos inside] at next
  have head := wrapper_fragment (ops := testIndex) (by decide +kernel) (res.loaded .wrapper)
    (c.code .wrapper) cursor.pc fields.2.2.2 ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have args := arguments_fields (tested s) fields.2.2.2
  have middle := arguments_path next fields.2.2.2 (head.keeps_code (c.code .wrapper) (res.loaded .wrapper)) (c.code .wrapper)
  have combined := head.append middle
  have callPC : (arguments (tested s)).rip = base + 45#64 := by
    rw [args.2.1, next, BitVec.add_assoc]
    rfl
  have sp : (arguments (tested s)).regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    rw [args.1, fields.2.1]
    simpa [Regs.get_set_ne] using cursor.stack
  have edge := call_path c callPC args.2.2.2 sp (combined.keeps_code (c.code .wrapper) (res.loaded .wrapper))
  have ran := combined.append edge
  have addr : (callState base s).regs.get .rsp = c.cpu.regs.get .rsp - 64#64 := by
    simp only [callState, enteredChild, Regs.get_set_same, sp, BitVec.sub_sub]
    rfl
  refine ⟨⟨rfl, args.2.2.2, addr, ?_, ?_, ?_⟩, ran, res.advance ran, ?_, ?_⟩
  · simp only [callState, enteredChild, Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ .rsi)]
    rw [args.1, fields.2.1]
    simp [Regs.get_set_ne, cursor.output, cursor.index, shift_offset]
    rfl
  · simp only [callState, enteredChild, Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ .rdi)]
    rw [args.1, fields.2.1]
    simp [cursor.input, cursor.index, shift_offset]
    exact BitVec.add_comm _ _
  · simp only [callState, enteredChild, Regs.get_set_same, readSize_writeSize_q, continueAt]
  · simp only [callState, enteredChild, args.2.2.1, fields.2.2.1, sp, BitVec.sub_sub]
    rfl
  · intro r held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [callState, enteredChild, args.1, fields.2.1]
      simp [Regs.get_set_ne]

end Crypto.Kzg.BlobToPoly.X86_64
