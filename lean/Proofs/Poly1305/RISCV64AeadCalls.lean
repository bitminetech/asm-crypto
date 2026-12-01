import Proofs.Poly1305.RISCV64AeadLinked
import Proofs.ChaCha20.RISCV64XorEqual

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.ChaCha20.RISCV64 (BlockEntry BlockGrants BlockResult block_replay block_serial reserveBlock runBlock blockPath
  XorEntry XorResult WrapperStackGrants StreamGrants wrapperReserve streamSetup loadedLinked xor_replay xor_serial xorPath runXor)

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

theorem aead_xor_call {base mode} (label : CallLabel) (s : CPU) (site : CallReady base label s)
    (kind : label.callee = .chaCha20Xor) (member : label.caller ∈ aeadRoutines mode)
    (entry : XorEntry (enteredCall base label s))
    (slots : WrapperStackGrants (wrapperReserve (enteredCall base label s)) s.mem)
    (grants : StreamGrants (streamSetup (enteredCall base label s)) s.mem)
    (image : loadedLinked (routineAddress base .chaCha20) (enteredCall base label s))
    (alignment : (routineAddress base .chaCha20).toNat % 2 = 0)
    (block : s.mem.canExec (routineAddress base .chaCha20) Crypto.ChaCha20.RISCV64.blockSize = true)
    (xor : s.mem.canExec (routineAddress base .chaCha20Xor) Crypto.ChaCha20.RISCV64.xorSize = true) :
    let inside := enteredCall base label s
    let out := runXor inside
    ∃ events : List (List Access), AeadReplay mode base s events out ∧
      Crypto.ChaCha20.RISCV64.LinkedExecution (routineAddress base .chaCha20) inside (xorPath inside) events.tail out ∧
      XorResult inside out ∧ out.pc = resume base label ∧ out.reg 2#5 = s.reg 2#5 ∧
      events = [.fetch (callPC base label) 4] :: events.tail := by
  let inside := enteredCall base label s
  have pc : inside.pc = routineAddress base .chaCha20Xor := by simp only [inside, enteredCall, kind]
  have start : inside.pc = routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset :=
    pc.trans (chacha_addresses base)
  rw [chacha_addresses] at xor
  have body := xor_replay inside entry slots grants alignment start image block xor
  have facts := xor_serial inside entry
  refine ⟨_, .append (.poly (site.start member)) (.cipher body body.keeps_platform), body, facts,
    facts.returns.trans (enteredCall_link base label s),
    facts.stack.trans (enteredCall_reg base label s 2#5 (by decide)), ?_⟩
  let tail := Crypto.ChaCha20.RISCV64.observations (xorPath inside) inside
  change [Access.fetch s.pc 4] :: tail = [Access.fetch (callPC base label) 4] :: tail
  rw [site.pc]

end Crypto.Poly1305.RISCV64
