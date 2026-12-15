import Proofs.Secp256k1PublicKey.RISCVRejectTrace
import Proofs.Secp256k1PublicKey.RISCVAcceptReplay
import Proofs.X25519Invert.RISCV64Public

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append execute projectAll public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.Secp256k1.PointMul.RISCV64 (dataEvents restore_public restoreCode)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

private theorem same_two {s t : CPU} {a b : Reg}
    (pc : s.pc = t.pc) (sameA : s.reg a = t.reg a) (sameB : s.reg b = t.reg b) :
    PublicFlow [a,b] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact sameA
  · exact sameB

theorem accepted_setup_public {base : Addr} {s t : CPU} (c : Invocation base s) (d : Invocation base t)
    (h : SamePublic s t) (yes : valid (inputValue s) = true) :
    observations setupMul (tested s) = observations setupMul (tested t) := by
  have yesT := h.acceptance.symm.trans yes
  have pc := (accepted_pc c yes).trans (accepted_pc d yesT).symm
  have stack : (tested s).reg 2#5 = (tested t).reg 2#5 :=
    ((native_gate c).stack.trans (enter_native s).sp).trans ((congrArg (· - 400#64) h.stack).trans
      ((native_gate d).stack.trans (enter_native t).sp).symm)
  have same : PublicFlow [2#5] (tested s) (tested t) := ⟨pc, by
    intro r hit
    rw [List.mem_singleton] at hit
    exact hit.symm ▸ stack⟩
  have phase {a b : CPU} {ops : List Op} {known : List Reg} (flow : PublicFlow known a b)
      (check : ((projectAll ops).bind fun insns => publicPath insns known).isSome = true) :
      observations ops a = observations ops b := by
    obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp check
    exact (public_fragment flow cert).1
  have start : observations (storeScalar ++ locate (-0x3bc#64)) (tested s) =
      observations (storeScalar ++ locate (-0x3bc#64)) (tested t) :=
    phase same (by decide +kernel)
  have savedPC : (scalarSaved s).pc = (scalarSaved t).pc :=
    (scalar_stored (tested s)).pc.trans ((congrArg (· + 8#64) pc).trans (scalar_stored (tested t)).pc.symm)
  have gs := located (scalarSaved s) (-0x3bc#64)
  have gt := located (scalarSaved t) (-0x3bc#64)
  have ptrG : (generatorLocated s).reg 6#5 = (generatorLocated t).reg 6#5 :=
    gs.table.trans ((congrArg (fun p => p + 0x3000#64 + (-0x3bc#64)) savedPC).trans gt.table.symm)
  have pcG : (generatorLocated s).pc = (generatorLocated t).pc :=
    gs.pc.trans ((congrArg (· + 8#64) savedPC).trans gt.pc.symm)
  have savedSP : (scalarSaved s).reg 2#5 = (scalarSaved t).reg 2#5 := by
    change (scalarSaved s).regs[2] = (scalarSaved t).regs[2]
    rw [show (scalarSaved s).regs = (tested s).regs from (scalar_stored (tested s)).regs,
      show (scalarSaved t).regs = (tested t).regs from (scalar_stored (tested t)).regs]
    exact stack
  have spG : (generatorLocated s).reg 2#5 = (generatorLocated t).reg 2#5 :=
    gs.stack.trans (savedSP.trans gt.stack.symm)
  have block : observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyGenerator 8)) (generatorLocated s) =
      observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyGenerator 8)) (generatorLocated t) :=
    phase (same_two pcG spG ptrG) (by decide +kernel)
  have cs := generator_ready c yes
  have ct := generator_ready d yesT
  have copiedPC : (generatorCopied s).pc = (generatorCopied t).pc :=
    cs.pc.trans ((congrArg (· + 48#64) pcG).trans ct.pc.symm)
  have mid : observations (locate (-0x4c4#64)) (generatorCopied s) =
      observations (locate (-0x4c4#64)) (generatorCopied t) := by
    have empty : PublicFlow [] (generatorCopied s) (generatorCopied t) := ⟨copiedPC, by simp⟩
    exact phase empty (by decide +kernel)
  have us := located (generatorCopied s) (-0x4c4#64)
  have ut := located (generatorCopied t) (-0x4c4#64)
  have pcU : (unitLocated s).pc = (unitLocated t).pc :=
    us.pc.trans ((congrArg (· + 8#64) copiedPC).trans ut.pc.symm)
  have spU : (unitLocated s).reg 2#5 = (unitLocated t).reg 2#5 :=
    us.stack.trans ((cs.registers 2#5 (by decide)).trans (spG.trans
      ((ct.registers 2#5 (by decide)).symm.trans ut.stack.symm)))
  have ptrU : (unitLocated s).reg 6#5 = (unitLocated t).reg 6#5 :=
    us.table.trans ((congrArg (fun p => p + 0x3000#64 + (-0x4c4#64)) copiedPC).trans ut.table.symm)
  have finish : observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyUnit 4)) (unitLocated s) =
      observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyUnit 4)) (unitLocated t) :=
    phase (same_two pcU spU ptrU) (by decide +kernel)
  have app (xs ys : List Op) (v : CPU) :
      execute (xs ++ ys) v = execute ys (execute xs v) := by simp only [execute, List.foldl_append]
  simp only [setupMul, observations_append, app] at start ⊢
  change (((observations storeScalar (tested s) ++ observations (locate (-0x3bc#64)) (scalarSaved s)) ++
    observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyGenerator 8)) (generatorLocated s)) ++
    observations (locate (-0x4c4#64)) (generatorCopied s)) ++
    observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyUnit 4)) (unitLocated s) =
    (((observations storeScalar (tested t) ++ observations (locate (-0x3bc#64)) (scalarSaved t)) ++
    observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyGenerator 8)) (generatorLocated t)) ++
    observations (locate (-0x4c4#64)) (generatorCopied t)) ++
    observations (PointMul.RISCV64.liftPoly (PointAdd.RISCV64.copies copyUnit 4)) (unitLocated t)
  change observations storeScalar (tested s) ++ observations (locate (-0x3bc#64)) (scalarSaved s) =
    observations storeScalar (tested t) ++ observations (locate (-0x3bc#64)) (scalarSaved t) at start
  rw [start, block, mid, finish]

theorem accepted_mul_edge_public {base : Addr} {s t : CPU}
    (c : Invocation base s) (d : Invocation base t) (h : SamePublic s t) (yes : valid (inputValue s) = true) :
    observations (mulArguments ++ [callMul]) (mulPrepared s) =
    observations (mulArguments ++ [callMul]) (mulPrepared t) := by
  have yesT := h.acceptance.symm.trans yes
  have pc := (prepared_pc c yes).trans (prepared_pc d yesT).symm
  have noData : dataEvents (mulArguments ++ [callMul]) (mulPrepared s) =
      dataEvents (mulArguments ++ [callMul]) (mulPrepared t) := by
    change ([] : List Access) = []
    rfl
  exact fragment_public (child_edges_checked 0).1 pc noData

theorem accepted_affine_edge_public {base : Addr} {s t : CPU}
    (a : s.pc = base + 534#64) (b : t.pc = base + 534#64) :
    observations (affineArguments ++ [callAffine]) s = observations (affineArguments ++ [callAffine]) t := by
  have noData : dataEvents (affineArguments ++ [callAffine]) s = dataEvents (affineArguments ++ [callAffine]) t := by
    change ([] : List Access) = []
    rfl
  exact fragment_public (child_edges_checked 0).2 (a.trans b.symm) noData

theorem accepted_output_public {base : Addr} {s t a b : CPU} {x y : Nat × Nat}
    (first : AffineReady base s a x) (second : AffineReady base t b y) (same : SamePublic s t) :
    observations successCode a = observations successCode b := by
  have pc := first.pc.trans second.pc.symm
  have sp := first.sp.trans ((congrArg (· - 400#64) same.stack).trans second.sp.symm)
  have ptr := first.pointer.trans (same.output.trans second.pointer.symm)
  have flow : PublicFlow [2#5, 18#5] a b := same_two pc sp ptr
  have check : ((projectAll successCode).bind fun insns => publicPath insns [2#5, 18#5]).isSome = true := by decide +kernel
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp check
  exact (public_fragment flow cert).1

theorem accepted_return_public {base : Addr} {s t a b : CPU} {x y : Nat × Nat}
    (first : Serialized base s a x) (second : Serialized base t b y) (same : SamePublic s t) :
    observations restoreCode a = observations restoreCode b :=
  restore_public (first.pc.trans second.pc.symm)
    (first.stack.trans ((congrArg (· - 400#64) same.stack).trans second.stack.symm))

theorem mul_path_public {base : Addr} {s t : CPU} (c : Invocation base s) (d : Invocation base t)
    (h : SamePublic s t) (yes : valid (inputValue s) = true) :
    (((observations entryCode s ++ observations gate (entered s)) ++ observations setupMul (tested s)) ++
      observations (mulArguments ++ [callMul]) (mulPrepared s)) =
    (((observations entryCode t ++ observations gate (entered t)) ++ observations setupMul (tested t)) ++
      observations (mulArguments ++ [callMul]) (mulPrepared t)) := by
  have pc := (enter_native s).pc.trans ((congrArg (· + 328#64) h.pc).trans (enter_native t).pc.symm)
  rw [entry_public h, gate_public pc, accepted_setup_public c d h yes, accepted_mul_edge_public c d h yes]

end Crypto.Secp256k1.PublicKey.RISCV64
