import Proofs.Secp256k1PointAffine.RISCVResult
import Proofs.P256ModMul.RISCVTrace

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_zero)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)
open Crypto.X25519.Invert.RISCV64 (observations observations_append execute projectAll public_fragment)
open Crypto.BlsFp6Mul.RISCV64 (view_pc view_register)

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

structure SameEntry (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  output : s.reg 11 = t.reg 11
  input : s.reg 10 = t.reg 10
  ret : s.reg 1 = t.reg 1

structure SameWork (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  input : s.reg 18 = t.reg 18
  output : s.reg 9 = t.reg 9
  pool : s.reg 21 = t.reg 21

private theorem work_flow {s t : CPU} (h : SameWork s t) : PublicFlow [2, 9, 18, 21] s t := by
  refine ⟨h.pc, ?_⟩
  intro reg hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact h.stack
  · exact h.output
  · exact h.input
  · exact h.pool

private theorem work_address {s t : CPU} (h : SameWork s t) (op : Operand) :
    slotAddress s op = slotAddress t op := by cases op <;> simp only [slotAddress, h.stack, h.input, h.output]

private theorem SameWork.after {s t u v : CPU} (h : SameWork s t) (a : Registers s u)
    (b : Registers t v) (pc : u.pc = v.pc) : SameWork u v :=
  ⟨pc, a.stack.trans (h.stack.trans b.stack.symm), a.input.trans (h.input.trans b.input.symm),
    a.output.trans (h.output.trans b.output.symm), a.table.trans (h.pool.trans b.table.symm)⟩

private theorem paired_fragment {ops : List Crypto.X25519.Invert.RISCV64.Op} {s t : CPU} {regs : List Reg}
    (same : PublicFlow regs s t) (cert : ((projectAll ops).bind fun decoded => publicPath decoded regs).isSome = true) :
    observations ops s = observations ops t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp cert
  exact (public_fragment same checked).1

private theorem product_trace_public {base : Addr} {s t : CPU} (i : ProductIndex) (same : SameWork s t)
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    productEvents i s = productEvents i t := by
  have ea := entered_effect base i s pc
  have eb := entered_effect base i t (same.pc.symm.trans pc)
  have shared : PublicFlow Crypto.P256.ModMul.RISCV64.initialRegisters (entered i s) (entered i t) := by
    refine ⟨ea.pc.trans eb.pc.symm, ?_⟩
    intro reg held
    simp only [Crypto.P256.ModMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ea.link.trans eb.link.symm
    · exact ea.stack.trans (same.stack.trans eb.stack.symm)
    · exact ea.lhs.trans ((work_address same _).trans eb.lhs.symm)
    · exact ea.rhs.trans ((work_address same _).trans eb.rhs.symm)
    · exact ea.modulus.trans (same.pool.trans eb.modulus.symm)
    · exact ea.output.trans ((work_address same _).trans eb.output.symm)
  have body := Crypto.Ed25519.ScalarMul.RISCV64.public_trace shared
  have all : ∀ j : ProductIndex, ((projectAll ((arguments (product j) ++ [jump j]).map liftProduct)).bind
      fun decoded => publicPath decoded [2, 9, 18, 21]).isSome = true := by decide +kernel
  have args : enteredEvents i s = enteredEvents i t := paired_fragment (work_flow same) (all i)
  simp only [productEvents, args, body]

attribute [local irreducible] performed in
private theorem products_trace_public {base : Addr} {s t : CPU} (same : SameWork s t)
    (pc : s.pc = base + 58#64) (ra : ProductControls base s) (rb : ProductControls base t) :
    allProductEvents s = allProductEvents t := by
  have a2 := ra.r0.registers.trans ra.r1.registers
  have b2 := rb.r0.registers.trans rb.r1.registers
  have same1 := same.after ra.r0.registers rb.r0.registers (ra.r0.pc.trans rb.r0.pc.symm)
  have same2 := same.after a2 b2 (ra.r1.pc.trans rb.r1.pc.symm)
  have trace0 := product_trace_public 0 same pc
  have trace1 := product_trace_public 1 same1 ra.r0.pc
  have trace2 := product_trace_public 2 same2 ra.r1.pc
  simp only [allProductEvents, trace0, trace1, trace2]

private theorem entry_public {s t : CPU} (same : SameEntry s t) : entryEvents s = entryEvents t := by
  have publicStart : PublicFlow [2, 10, 11] s t := by
    refine ⟨same.pc, ?_⟩
    intro reg h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact same.stack
    · exact same.input
    · exact same.output
  have openCode : ((projectAll ((callerEnter 96 ++ savePointers).map liftProduct)).bind
    fun decoded => publicPath decoded [2, 10, 11]).isSome = true := by decide +kernel
  have opened := paired_fragment publicStart openCode
  have sa := open_frame_effect s
  have ta := open_frame_effect t
  have sb := seed_frame_effect (openFrame s)
  have tb := seed_frame_effect (openFrame t)
  have openSP := sa.stack.trans ((congrArg (fun p => p - 160#64) same.stack).trans ta.stack.symm)
  have openPC := sa.pc.trans ((congrArg (fun p => p + 28#64) same.pc).trans ta.pc.symm)
  have publicSeed : PublicFlow [2] (openFrame s) (openFrame t) := by
    refine ⟨openPC, ?_⟩
    intro r hit
    obtain rfl := List.mem_singleton.mp hit
    exact openSP
  have seedCode : ((projectAll (initializeOne.map liftProduct)).bind
    fun decoded => publicPath decoded [2]).isSome = true := by decide +kernel
  have seeded := paired_fragment publicSeed seedCode
  have work : SameWork (seedFrame (openFrame s)) (seedFrame (openFrame t)) :=
    ⟨sb.pc.trans ((congrArg (fun p => p + 10#64) openPC).trans tb.pc.symm),
      sb.stack.trans (openSP.trans tb.stack.symm),
      sb.input.trans ((sa.input.trans (same.input.trans ta.input.symm)).trans tb.input.symm),
      sb.output.trans ((sa.output.trans (same.output.trans ta.output.symm)).trans tb.output.symm),
      sb.pool.trans ((sa.pool.trans ((congrArg (fun p => p + 0x7a8#64) same.pc).trans ta.pool.symm)).trans tb.pool.symm)⟩
  have entering : ((projectAll ((powerArguments ++ [powerJump]).map liftProduct)).bind
    fun decoded => publicPath decoded [2, 9, 18, 21]).isSome = true := by decide +kernel
  have next : powerEntryEvents (seedFrame (openFrame s)) = powerEntryEvents (seedFrame (openFrame t)) :=
    paired_fragment (work_flow work) entering
  simp only [entryEvents, opened, seeded, next]

private theorem exponentiation_public {base : Addr} {s t : CPU}
    (a : Invocation base s) (b : Invocation base t) (same : SameEntry s t)
    (c d : Crypto.Secp256k1.ModPow.RISCV64.Invocation (powerBase base))
    (ca : c.cpu = powerView base (powerEntry s)) (cb : d.cpu = powerView base (powerEntry t))
    (ea : Crypto.Secp256k1.ModPow.RISCV64.initialExponent c.cpu = exponent)
    (eb : Crypto.Secp256k1.ModPow.RISCV64.initialExponent d.cpu = exponent) : c.trace = d.trace := by
  obtain ⟨_, sa, ss, sEntry⟩ := a.enter_power
  obtain ⟨_, ta, ts, tEntry⟩ := b.enter_power
  have stack := sa.stack.trans ((congrArg (fun p => p - 160#64) same.stack).trans ta.stack.symm)
  have seededStack := ss.stack.trans (stack.trans ts.stack.symm)
  have seedInput := ss.input.trans ((sa.input.trans (same.input.trans ta.input.symm)).trans ts.input.symm)
  have seedPool := ss.pool.trans ((sa.pool.trans ((congrArg (fun v => v + 0x7a8#64) same.pc).trans ta.pool.symm)).trans ts.pool.symm)
  apply Crypto.Secp256k1.ModPow.RISCV64.Invocation.public_trace
  refine ⟨⟨?_, ?_⟩, ea.trans eb.symm, ?_⟩
  · simpa only [ca, cb, powerView, view_pc] using sEntry.pc.trans tEntry.pc.symm
  · intro r member
    simp only [Crypto.Secp256k1.ModPow.RISCV64.entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [reg_zero, reg_zero]
    · simpa only [ca, cb, powerView, view_register] using sEntry.stack.trans (seededStack.trans tEntry.stack.symm)
    · simpa only [ca, cb, powerView, view_register] using
        sEntry.input.trans ((congrArg (fun r => r + 64#64) seedInput).trans tEntry.input.symm)
    · simpa only [ca, cb, powerView, view_register] using sEntry.exponent.trans tEntry.exponent.symm
    · simpa only [ca, cb, powerView, view_register] using sEntry.pool.trans (seedPool.trans tEntry.pool.symm)
    · simpa only [ca, cb, powerView, view_register] using sEntry.output.trans (seededStack.trans tEntry.output.symm)
  · simpa only [ca, cb, powerView, view_register] using sEntry.link.trans tEntry.link.symm

private def restorePrefix := ((callerLeave 96).map liftProduct).take 8

private theorem closing_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations ((callerLeave 96).map liftProduct) s = observations ((callerLeave 96).map liftProduct) t := by
  have shape : (callerLeave 96).map liftProduct = restorePrefix ++ [Crypto.X25519.Invert.RISCV64.scalar .ret 2] := by
    decide +kernel
  have code : ((projectAll restorePrefix).bind fun decoded => publicPath decoded [2]).isSome = true := by decide +kernel
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp code
  have same : PublicFlow [2] s t := by
    refine ⟨pc, ?_⟩
    intro r hit
    obtain rfl := List.mem_singleton.mp hit
    exact sp
  have observed := public_fragment same cert
  rw [shape, observations_append, observations_append, observed.1]
  change _ ++ [[Access.fetch (execute restorePrefix s).pc 2]] =
    _ ++ [[Access.fetch (execute restorePrefix t).pc 2]]
  rw [observed.2.pc]

theorem Invocation.execute_pair_transcript {base : Addr} {s t : CPU} (a : Invocation base s) (b : Invocation base t)
    (same : SameEntry s t) :
    ∃ outS outT events, Replay (imagesAt base) s events outS ∧ Replay (imagesAt base) t events outT ∧
      Result s outS a.inputPoint ∧ Result t outT b.inputPoint ∧
      ∃ (mid : CPU) (power : Crypto.Secp256k1.ModPow.RISCV64.Invocation (powerBase base)),
        events = transcript s mid power.trace := by
  obtain ⟨p, cp, first, ra, ap, am, ac, ae, _⟩ := a.execute
  obtain ⟨q, cq, second, rb, bp, bm, bc, be, _⟩ := b.execute
  have work : SameWork p q := ⟨ap.pc.trans bp.pc.symm,
    ap.sp.trans ((congrArg (fun z => z - 160#64) same.stack).trans bp.sp.symm),
    ap.input.trans (same.input.trans bp.input.symm), ap.output.trans (same.output.trans bp.output.symm),
    ap.pool.trans bp.pool.symm⟩
  have trace : transcript s p cp.trace = transcript t q cq.trace := by
    unfold transcript
    rw [entry_public same, exponentiation_public a b same cp cq ac bc ae be,
      products_trace_public work ap.pc am.control bm.control,
      closing_public (am.pc.trans bm.pc.symm) (am.frame.stack.trans (work.stack.trans bm.frame.stack.symm))]
  exact ⟨_, _, _, first, trace.symm ▸ second, ra, rb, _,cp,rfl⟩

theorem Invocation.execute_pair {base : Addr} {s t : CPU} (a : Invocation base s) (b : Invocation base t)
    (same : SameEntry s t) :
    ∃ outS outT events, Replay (imagesAt base) s events outS ∧ Replay (imagesAt base) t events outT ∧
      Result s outS a.inputPoint ∧ Result t outT b.inputPoint := by
  obtain ⟨l,r,ev,p₀,q₀,rl,rr,_⟩ := a.execute_pair_transcript b same
  exact ⟨l,r,ev,p₀,q₀,rl,rr⟩

end Crypto.Secp256k1.PointAffine.RISCV64
