import Proofs.Ed25519Hash.RISCV64Completed

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_zero)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution PublicFlow publicPath public_path
  execute scalar)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePoly_eq scalarReturn_observedPublic)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (initTraceObserved)
open Crypto.SHA512Update.RISCV64 (CallerMemory fill oldCount)
open Crypto.SHA512Update.ARM64 (readInput)
open Crypto.Reference (ByteList)
open Crypto.Reference.Ed25519HashRFC (reference)

structure PublicCall {base : Addr} (s t : StreamingCall base) : Prop where
  stack : s.cpu.reg 2#5 = t.cpu.reg 2#5
  prefixPtr : s.cpu.reg 10#5 = t.cpu.reg 10#5
  length : s.cpu.reg 11#5 = t.cpu.reg 11#5
  message : s.cpu.reg 12#5 = t.cpu.reg 12#5
  output : s.cpu.reg 13#5 = t.cpu.reg 13#5
  link : s.cpu.reg 1#5 = t.cpu.reg 1#5
  words : s.words = t.words
  offset : s.message.offset = t.message.offset
  count : s.message.bytes.size = t.message.bytes.size

theorem PublicCall.frame {base : Addr} {s t : StreamingCall base} (h : PublicCall s t) :
    frameBase s.cpu = frameBase t.cpu :=
  congrArg (· - 416#64) h.stack

theorem PublicCall.width {base : Addr} {s t : StreamingCall base} (h : PublicCall s t) :
    s.prefixBytes.size = t.prefixBytes.size := by rw [s.prefixWidth, t.prefixWidth, h.words]

private theorem observePublic {code : List Crypto.Poly1305.RISCV64.Op} {rs : List Reg} {s t : CPU}
    (same : PublicFlow rs s t) (defined : (publicPath code rs).isSome = true) :
    observePolyCode code s = observePolyCode code t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, _⟩ := public_path checked same
  exact (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)

theorem handoff_observed (child : HashChild) {s t : CPU} (pc : s.pc = t.pc) :
    observePolyCode child.phase.program s = observePolyCode child.phase.program t := by
  cases child <;> first
  | change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 4]] =
      [[Access.fetch t.pc 2], [.fetch (t.pc + 2#64) 4]]
    rw [pc]
  | change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64) 4]] =
      [[Access.fetch t.pc 2], [.fetch (t.pc + 2#64) 2], [.fetch (t.pc + 2#64 + 2#64) 4]]
    rw [pc]

private theorem opened_observed {base : Addr} {s t : StreamingCall base} (h : PublicCall s t) :
    openedEvents s.cpu = openedEvents t.cpu := by
  have front : PublicFlow [0, 2] s.cpu t.cpu := by
    refine ⟨s.pc.trans t.pc.symm, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [reg_zero, reg_zero]
    · exact h.stack
  have header : PublicFlow [0, 2, 11] (entered s.cpu) (entered t.cpu) := by
    refine ⟨?_, ?_⟩
    · rw [entered, entered, (caller_enter_execution s.cpu 304).2.1,
        (caller_enter_execution t.cpu 304).2.1, s.pc, t.pc]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [reg_zero, reg_zero]
      · exact (entered_stack s.cpu).trans (h.frame.trans (entered_stack t.cpu).symm)
      · rw [entered_reg _ _ (by decide), entered_reg _ _ (by decide)]
        exact h.length
  rw [openedEvents, openedEvents, observePublic front (by decide +kernel),
    observePublic header (by decide +kernel)]

private theorem copied_observed {base : Addr} {s t : StreamingCall base} (h : PublicCall s t)
    (rs : ScopedPermissions s.scope s.cpu.mem) (rt : ScopedPermissions t.scope t.cpu.mem) :
    copiedEvents s.cpu s.words = copiedEvents t.cpu t.words := by
  obtain ⟨_, viewS, placeS⟩ := copied_replay s.text s.pc rs s.opening
  obtain ⟨_, viewT, placeT⟩ := copied_replay t.text t.pc rt t.opening
  have same := copyEvents_same placeS (h.words.symm ▸ placeT) (Nat.le_refl _)
    (viewS.pc.trans viewT.pc.symm) (viewS.source.trans (h.prefixPtr.trans viewT.source.symm))
    (viewS.destination.trans ((congrArg (· + 232#64) h.frame).trans viewT.destination.symm))
  rw [copiedEvents, copiedEvents, opened_observed h, same, h.words]

private theorem copied_at_init {base : Addr} (s : StreamingCall base)
    (r : ScopedPermissions s.scope s.cpu.mem) :
    (copied s.cpu s.words).pc = base + 64#64 ∧ (copied s.cpu s.words).reg 2#5 = frameBase s.cpu := by
  obtain ⟨_, front, place⟩ := copied_replay s.text s.pc r s.opening
  have state := prefix_effect _ _ place s.words (Nat.le_refl _)
  refine ⟨?_, state.stack.trans front.stack⟩
  rw [copied, state.pc, if_neg (Nat.lt_irrefl _), front.pc, BitVec.add_assoc]
  rfl

private theorem initialized_observed {base : Addr} {s t : StreamingCall base} (h : PublicCall s t)
    (rs : ScopedPermissions s.scope s.cpu.mem) (rt : ScopedPermissions t.scope t.cpu.mem) :
    initializedEvents s.cpu s.words = initializedEvents t.cpu t.words := by
  obtain ⟨pcS, spS⟩ := copied_at_init s rs
  obtain ⟨pcT, spT⟩ := copied_at_init t rt
  have edgeS := handoff .init base (copied s.cpu s.words) pcS
  have edgeT := handoff .init base (copied t.cpu t.words) pcT
  have same : PublicFlow [0, 1, 10] (initEntry s.cpu s.words) (initEntry t.cpu t.words) := by
    refine ⟨edgeS.pc.trans edgeT.pc.symm, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [reg_zero, reg_zero]
    · exact edgeS.link.trans edgeT.link.symm
    · exact edgeS.context.trans (spS.trans (h.frame.trans (spT.symm.trans edgeT.context.symm)))
  rw [initializedEvents, initializedEvents, copied_observed h rs rt,
    handoff_observed _ (pcS.trans pcT.symm), initTraceObserved same]

theorem prefix_observed {base : Addr} {s t : StreamingCall base} (h : PublicCall s t)
    (rs : ScopedPermissions s.scope s.cpu.mem) (rt : ScopedPermissions t.scope t.cpu.mem) :
    prefixEvents s = prefixEvents t := by
  obtain ⟨_, initS⟩ := initialized_replay s.text s.pc rs s.opening s.initLink
  obtain ⟨_, initT⟩ := initialized_replay t.text t.pc rt t.opening t.initLink
  rw [prefixEvents, prefixEvents, initialized_observed h rs rt, handoff_observed _ (initS.pc.trans initT.pc.symm)]

theorem return_observed {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observePolyCode (callerLeave 304) s = observePolyCode (callerLeave 304) t := by
  have shape : callerLeave 304 = (callerLeave 304).dropLast ++ [scalar .ret 2] := by decide +kernel
  rw [shape]
  apply scalarReturn_observedPublic (code := (callerLeave 304).dropLast)
  · refine ⟨pc, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [reg_zero, reg_zero]
    · exact stack
  · decide +kernel

end Crypto.Ed25519.Hash.RISCV64
