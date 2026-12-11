import Proofs.X25519Invert.X86Fragments

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect move move_effect DataGrants DataPermitted)
open Crypto.X25519.Mul.Standard.X86_64 (Grants SpanOutside stackBase StackReads OutputGrants)

def CallSite.prepareOffset : CallSite → Nat
  | .square => 0x3e
  | .multiply => 0x6c

def CallSite.destOffset : CallSite → Val
  | .square => 0#64
  | .multiply => 32#64

def CallSite.leftOffset : CallSite → Val
  | .square => 32#64
  | .multiply => 0#64

def CallSite.rightAddress (site : CallSite) (s : Cpu) : Val :=
  match site with
  | .square => s.regs.get .rsp + 32
  | .multiply => s.regs.get .r13

def CallSite.setup : CallSite → List Instr
  | .square => [leaWord .rdi .rsp 32 5, leaWord .rsi .rsp 32 5, move .rdx .rsp]
  | .multiply => [move .rdi .rsp, move .rsi .r13, leaWord .rdx .rsp 32 5]

def CallSite.prepare (site : CallSite) (s : Cpu) := execute site.setup s

def CallSite.callee (site : CallSite) (s : Cpu) := site.enter (site.prepare s)

def CallSite.product (site : CallSite) (s : Cpu) := execute mulProgram (site.callee s)

theorem CallSite.prepare_checked (site : CallSite) : checkFragment site.prepareOffset site.setup = true := by
  cases site <;> decide +kernel

theorem CallSite.prepare_effect (site : CallSite) (s : Cpu) (live : s.ms = none) :
    let out := site.prepare s
    out.rip = s.rip + (if site.prepareOffset = 0x3e then 13#64 else 11#64) ∧ out.ms = none ∧ out.mem = s.mem ∧
      out.regs = ((s.regs.set .rdi (s.regs.get .rsp + site.leftOffset)).set .rsi (site.rightAddress s)).set
        .rdx (s.regs.get .rsp + site.destOffset) := by
  cases site <;>
    simp (config := {decide := true}) [CallSite.prepare, CallSite.setup, CallSite.prepareOffset, CallSite.leftOffset, CallSite.rightAddress, CallSite.destOffset,
      execute, lea_word_effect, move_effect, live, Regs.get_set_ne, BitVec.add_assoc]

theorem CallSite.prepare_grants (site : CallSite) (a : Authority) (s : Cpu) : DataGrants a site.setup s := by
  cases site <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

structure StackGrants (a : Authority) (s : Cpu) : Prop where
  squareRead : ∀ i : Fin 4, DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 (i.val * 8), 8⟩
  squareWrite : OutputGrants a (s.regs.get .rsp)
  inputApart : SpanOutside (s.regs.get .r13) (s.regs.get .rsp - 80#64)
  inputRead : ∀ i : Fin 4, DataPermitted a ⟨false, s.regs.get .r13 + BitVec.ofNat 64 (i.val * 8), 8⟩
  accumRead : ∀ i : Fin 4, DataPermitted a ⟨false, s.regs.get .rsp + 32#64 + BitVec.ofNat 64 (i.val * 8), 8⟩
  accumWrite : OutputGrants a (s.regs.get .rsp + 32#64)
  scratchRead : StackReads a (s.regs.get .rsp - 80#64)
  scratchWrite : ∀ i : Fin 8, DataPermitted a ⟨true, s.regs.get .rsp - 80#64 + BitVec.ofNat 64 (i.val * 8), 8⟩
  linkRead : DataPermitted a ⟨false, s.regs.get .rsp - 8#64, 8⟩
  linkWrite : DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩

structure CalleeArgs (site : CallSite) (s : Cpu) : Prop where
  dst : (site.callee s).regs.get .rdx = s.regs.get .rsp + site.destOffset
  left : (site.callee s).regs.get .rdi = s.regs.get .rsp + site.leftOffset
  right : (site.callee s).regs.get .rsi = site.rightAddress s
  stack : (site.callee s).regs.get .rsp = s.regs.get .rsp - 8#64
  scratch : stackBase (site.callee s) = s.regs.get .rsp - 80#64
  live : (site.callee s).ms = none
  writesLink : (site.callee s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) ((site.prepare s).rip + 5#64)

theorem CallSite.prepare_pc (site : CallSite) {base : Val} {s : Cpu} (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.prepareOffset) :
    (site.prepare s).rip = base + BitVec.ofNat 64 site.offset := by
  rw [(site.prepare_effect s live).1, pc, BitVec.add_assoc]
  cases site <;> rfl

theorem CallSite.arguments (site : CallSite) {base : Val} {s : Cpu} (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.prepareOffset)
    (target : canonical (base + BitVec.ofNat 64 multiplyOffset) = true) : CalleeArgs site s := by
  obtain ⟨_, status, mem, regs⟩ := site.prepare_effect s live
  have enter := site.enter_effect (site.prepare_pc live pc) status target
  have stack : (site.callee s).regs.get .rsp = s.regs.get .rsp - 8#64 := by
    change (site.enter (site.prepare s)).regs.get .rsp = _
    rw [enter, Regs.get_set_same, regs]
    rfl
  refine ⟨?_, ?_, ?_, stack, ?_, ?_, ?_⟩
  · change (site.enter (site.prepare s)).regs.get .rdx = _
    simp (config := {decide := true}) [enter, regs]
  · change (site.enter (site.prepare s)).regs.get .rdi = _
    simp (config := {decide := true}) [enter, regs]
  · change (site.enter (site.prepare s)).regs.get .rsi = _
    simp (config := {decide := true}) [enter, regs]
  · rw [stackBase, stack, BitVec.sub_sub]
    rfl
  · exact (congrArg Cpu.ms enter).trans status
  · change (site.enter (site.prepare s)).mem = _
    rw [enter, mem, regs]
    rfl

theorem CallSite.callee_grants (site : CallSite) {a : Authority} {s : Cpu}
    (args : CalleeArgs site s) (g : StackGrants a s) : Grants a (site.callee s) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [args.right]
    cases site
    · exact g.accumRead i
    · exact g.inputRead i
  · intro i
    rw [args.left]
    cases site
    · exact g.accumRead i
    · simpa only [CallSite.leftOffset, BitVec.add_zero] using g.squareRead i
  · exact args.scratch.symm ▸ g.scratchRead
  · intro i
    rw [args.scratch]
    exact g.scratchWrite i
  · rw [args.dst]
    cases site
    · simpa only [CallSite.destOffset, BitVec.add_zero] using g.squareWrite
    · exact g.accumWrite
  · rw [args.stack]
    exact g.linkRead

end Crypto.X25519.Invert.X86_64
