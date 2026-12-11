import Proofs.X25519Invert.RISCV64Operands

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.X25519.Mul.Standard.RISCV64 (SerialResult native_trace serial_effect)

structure CodeRights (base : Addr) (s : CPU) : Prop where
  permits : ∀ r : Routine, CodeGrants r.bytes (r.address base) s

theorem LinkedReplay.keeps_code_rights {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : LinkedReplay base s events t) (rights : CodeRights base s) : CodeRights base t := by
  induction path with
  | nil => exact rights
  | @step s t r op events fetched grants next ih =>
    refine ih ⟨?_⟩
    intro r
    have h := rights.permits r
    refine ⟨h.align, ?_⟩
    have perm := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) (r.address base)
      (Crypto.Keccak256.byteLength r.bytes)
    simpa only [Arm64.Memory.canExec, perm] using h.executable

private theorem CallSite.preparedPc (site : CallSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) :
    (site.prepare s).pc = base + BitVec.ofNat 64 site.offset := by
  rw [(site.prepare_effect s).1, pc, BitVec.add_assoc]
  cases site <;> rfl

private theorem CallSite.returnPcEven (site : CallSite) {base : Addr} {s : CPU}
    (right : CodeRights base s) (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) :
    ((site.prepare s).pc + 4#64).toNat % 2 = 0 := by
  have even := (right.permits .invert).align
  change (base + 0#64).toNat % 2 = 0 at even
  rw [BitVec.add_zero] at even
  rw [site.preparedPc pc, BitVec.add_assoc]
  cases site
  · change (base + 56#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (base.toNat + 56) % 2 ^ 64 % 2 = 0
    omega
  · change (base + 98#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (base.toNat + 98) % 2 ^ 64 % 2 = 0
    omega

def CallSite.events (site : CallSite) (s : CPU) : List (List Access) :=
  observations site.setup s ++ ([site.op.accesses (site.prepare s)] ++
    Crypto.Poly1305.RISCV64.observations mulProgram (site.callee s))

set_option maxRecDepth 8192 in
theorem CallSite.execute_product (site : CallSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) (code : LinkedCodeLoaded base s.mem)
    (right : CodeRights base s) (data : StackGrants s) :
    LinkedReplay base s (site.events s) (site.product s) ∧
      (site.product s).pc = base + BitVec.ofNat 64 site.offset + 4#64 ∧ SerialResult (site.callee s) (site.product s) ∧
      Crypto.Poly1305.RISCV64.Replay mulInstructions (Routine.multiply.address base) (site.callee s) mulProgram
        (Crypto.Poly1305.RISCV64.observations mulProgram (site.callee s)) (site.product s) := by
  let prep := site.prepare s
  let called := site.callee s
  let destination := Routine.multiply.address base
  have start : s.pc = Routine.invert.address base + BitVec.ofNat 64 site.prepareOffset := by
    simpa only [Routine.address, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc
  have first := fragment_replay site.setup_checked start code (right.permits .invert) (site.data_grants s)
  have atCall := site.preparedPc pc
  have atSite : prep.pc = Routine.invert.address base + BitVec.ofNat 64 site.offset := by
    simpa only [Routine.address, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atCall
  have before := first.keeps_code code
  have legal := first.keeps_code_rights right
  have range : site.offset < 2^64 := by cases site <;> decide
  have fetched := Routine.fetch_loaded before atSite range (show Routine.invert.decode site.offset = _ from site.decoded)
  have ev := executableAt (legal.permits .invert) site.offset 4 atSite (by cases site <;> decide) (by cases site <;> decide)
  have grants : (site.op.accesses prep).all (Access.permitted prep.mem) = true := by
    change ([Access.fetch prep.pc 4].all (Access.permitted prep.mem)) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using ev
  have call : LinkedReplay base prep [site.op.accesses prep] called := .step fetched grants (.nil _)
  have after := (first.append call).keeps_code code
  have afterRights := (first.append call).keeps_code_rights right
  have calleePC : called.pc = destination := by
    change (site.enter prep).pc = _
    rw [site.effect]
    change prep.pc + site.displacement = base + BitVec.ofNat 64 multiplyOffset
    rw [atCall, BitVec.add_assoc, site.target]
  obtain ⟨events, body⟩ := native_trace called calleePC (after.bytes .multiply) (afterRights.permits .multiply)
    (site.callee_grants s data)
  have all := first.append (call.append (LinkedReplay.of_multiply body after))
  have effect := serial_effect called
  have link : called.reg 1#5 = prep.pc + 4#64 := by
    change (site.enter prep).reg 1#5 = _
    rw [site.effect]
    change (prep.put 1#5 (prep.pc + 4#64)).reg 1#5 = _
    simp [Crypto.RISCV64.reg_put]
  have returned : (site.product s).pc = base + BitVec.ofNat 64 site.offset + 4#64 := by
    rw [show (site.product s).pc = _ from effect.ret, link]
    have cleared : (prep.pc + 4#64) &&& ~~~1#64 = prep.pc + 4#64 :=
      Crypto.HMACSHA256.RISCV64.aligned_link _ (site.returnPcEven right pc)
    exact cleared.trans (congrArg (· + 4#64) atCall)
  have sequence : events = Crypto.Poly1305.RISCV64.observations mulProgram (site.callee s) := body.observations_eq
  refine ⟨?_, returned, effect, sequence ▸ body⟩
  unfold CallSite.events
  rw [← sequence]
  exact all

end Crypto.X25519.Invert.RISCV64
