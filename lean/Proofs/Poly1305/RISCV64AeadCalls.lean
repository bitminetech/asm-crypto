import Proofs.Poly1305.RISCV64AeadLinked
import Proofs.ChaCha20.RISCV64XorStandard

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.ChaCha20.RISCV64 (BlockEntry BlockGrants BlockResult block_replay block_serial reserveBlock runBlock blockPath
  XorEntry XorResult WrapperStackGrants StreamGrants wrapperReserve streamSetup loadedLinked xor_replay xor_serial xorPath runXor xorWholePath xorPrefix xorCounterAddress xorCountAddress xorBufferState xor_prefix_effect xor_prefix_decoded xorBodyOffset xorOffset linked_fragment data_observations_append xor_data_granted)

theorem chacha_addresses (base : Word) :
    routineAddress base .chaCha20Xor =
      routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset := by
  simp only [routineAddress, routineOffset, chachaXorOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem AeadReplay.callReady {mode base s t events} (call : AeadInvocation base mode)
    (run : AeadReplay mode base s events t) (origin : s = call.cpu) (label : CallLabel)
    (caller : label.caller ∈ aeadRoutines mode) (callee : label.callee ∈ aeadRoutines mode)
    (pc : t.pc = callPC base label) : CallReady base label t := by
  subst s
  obtain ⟨grants, image⟩ := run.keeps_code (call.codeGrants _ caller) (call.code _ caller)
  exact ⟨pc, image, grants, (run.keeps_code (call.codeGrants _ callee) (call.code _ callee)).2⟩

theorem aead_block_call {base mode} (label : CallLabel) (s : CPU) (site : CallReady base label s)
    (kind : label.callee = .chaCha20) (member : label.caller ∈ aeadRoutines mode)
    (entry : BlockEntry (enteredCall base label s))
    (image : Crypto.ChaCha20.RISCV64.loaded (routineAddress base .chaCha20) (enteredCall base label s))
    (grants : BlockGrants (routineAddress base .chaCha20) (reserveBlock.step (enteredCall base label s))) :
    let inside := enteredCall base label s
    let out := runBlock inside
    ∃ events : List (List Access), AeadReplay mode base s events out ∧
      Crypto.ChaCha20.RISCV64.BlockReplay (routineAddress base .chaCha20) inside blockPath events.tail out ∧
      BlockResult inside out ∧ out.pc = resume base label ∧ out.reg 2#5 = s.reg 2#5 ∧
      events = [.fetch (callPC base label) 4] :: events.tail := by
  let inside := enteredCall base label s
  have pc : inside.pc = routineAddress base .chaCha20 := by simp only [inside, enteredCall, kind]
  obtain ⟨events, body⟩ := block_replay inside pc image grants
  have facts := block_serial inside entry
  refine ⟨_, .append (.poly (site.start member)) (.block body body.keeps_platform), body, facts,
    facts.returns.trans (enteredCall_link base label s),
    facts.stack.trans (enteredCall_reg base label s 2#5 (by decide)), ?_⟩
  change [Access.fetch s.pc 4] :: events = [Access.fetch (callPC base label) 4] :: events
  rw [site.pc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem aead_xor_call {base mode} (label : CallLabel) (s : CPU) (site : CallReady base label s)
    (kind : label.callee = .chaCha20Xor) (member : label.caller ∈ aeadRoutines mode)
    (counter : (Access.read (xorCounterAddress (enteredCall base label s)) .word).permitted s.mem = true)
    (count : (Access.read (xorCountAddress (enteredCall base label s)) .double).permitted s.mem = true)
    (entry : XorEntry (xorBufferState (enteredCall base label s)))
    (slots : WrapperStackGrants (wrapperReserve (xorBufferState (enteredCall base label s))) s.mem)
    (grants : StreamGrants (streamSetup (xorBufferState (enteredCall base label s))) s.mem)
    (image : loadedLinked (routineAddress base .chaCha20) (enteredCall base label s))
    (alignment : (routineAddress base .chaCha20).toNat % 2 = 0)
    (block : s.mem.canExec (routineAddress base .chaCha20) Crypto.ChaCha20.RISCV64.blockSize = true)
    (xor : s.mem.canExec (routineAddress base .chaCha20Xor) Crypto.ChaCha20.RISCV64.xorSize = true) :
    let called := enteredCall base label s
    let inside := xorBufferState called
    let out := runXor inside
    ∃ events : List (List Access), AeadReplay mode base s events out ∧
      Crypto.ChaCha20.RISCV64.LinkedExecution (routineAddress base .chaCha20) called (xorWholePath called) events.tail out ∧
      XorResult inside out ∧ out.pc = resume base label ∧ out.reg 2#5 = s.reg 2#5 ∧
      events = [.fetch (callPC base label) 4] :: events.tail := by
  let called := enteredCall base label s
  let inside := xorBufferState called
  have pc : called.pc = routineAddress base .chaCha20Xor := by simp only [called, enteredCall, kind]
  have start : called.pc = routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset :=
    pc.trans (chacha_addresses base)
  rw [chacha_addresses] at xor
  have ready : inside.pc = Crypto.ChaCha20.atByte (routineAddress base .chaCha20) xorBodyOffset := by
    change called.pc + 10#64 = _
    rw [start]
    exact Crypto.ChaCha20.atByte_add _ xorOffset 10
  have tail := xor_replay inside entry slots grants alignment ready image block xor
  have front := linked_fragment xor_prefix_decoded start
  rw [xor_prefix_effect] at front
  have path := front.append (Crypto.ChaCha20.RISCV64.xor_path inside entry alignment ready)
  have body := path.replay image alignment block xor (by
    rw [data_observations_append, xor_prefix_effect]
    intro access observed
    rcases List.mem_append.mp observed with earlier | later
    · rw [Crypto.ChaCha20.RISCV64.xor_prefix_data] at earlier
      simp only [List.mem_cons, List.not_mem_nil, or_false] at earlier
      rcases earlier with rfl | rfl
      · exact counter
      · exact count
    · exact xor_data_granted inside entry slots grants alignment ready block _ later)
  have facts := xor_serial inside entry
  have stable (r : Crypto.RISCV64.Reg) (keep : r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5) :
      inside.reg r = called.reg r := by
    rcases keep with rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [inside, xorBufferState, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
        Crypto.HMACSHA256.RISCV64.setPC]
  have platform := tail.keeps_platform
  refine ⟨_, .append (.poly (site.start member)) (.cipher body
    ⟨platform.1.trans (stable _ (by decide)), platform.2.trans (stable _ (by decide))⟩), body, facts,
    facts.returns.trans ((stable _ (by decide)).trans (enteredCall_link base label s)),
    facts.stack.trans ((stable _ (by decide)).trans (enteredCall_reg base label s 2#5 (by decide))), ?_⟩
  change [Access.fetch s.pc 4] :: _ = [Access.fetch (callPC base label) 4] :: _
  rw [site.pc]
  rfl

end Crypto.Poly1305.RISCV64
