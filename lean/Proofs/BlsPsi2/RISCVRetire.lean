import Proofs.BlsPsi2.RISCVOuter

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun)
open Crypto.BlsG2Affine.RISCV64 (SailPath)

private abbrev Realized {base : Addr} (c : Invocation base)
    (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (m : Machine) (initial expected : CPU) (events : List (List Access)) :=
  ∃ final actual, SailPath env (affineInverseBase base c.cpu) tick m initial events final actual ∧
    StateAgrees final actual ∧ SystemRegistersAgree m final ∧
    BorrowAgreement (scope base c.cpu).protected expected actual

private theorem join {base : Addr} {c : Invocation base} {env : MemorySchedule (scope base c.cpu).protected}
    {tick : Nat} {m : Machine} {initial expected result : CPU} {first rest : List (List Access)}
    (head : Realized c env tick m initial expected first) (board : ScalarBoard m)
    (tail : ∀ {mid actual}, ScalarBoard mid → StateAgrees mid actual →
      BorrowAgreement (scope base c.cpu).protected expected actual →
      Realized c env (tick+first.length) mid actual result rest) :
    Realized c env tick m initial result (first++rest) := by
  obtain ⟨mid,actual,run,state,safe,held⟩ := head
  obtain ⟨final,out,next,matched,stable,agree⟩ := tail (board.of_system safe) state held
  exact ⟨final,out,.append run next,matched,safe.trans stable,agree⟩

private theorem wrapper_piece {base : Addr} {c : Invocation base} {s t initial : CPU}
    {events : List (List Access)} (run : Replay riscvInstructions base s events t) (context : Context c s)
    (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m initial)
    (held : BorrowAgreement (scope base c.cpu).protected s initial) :
    Realized c env tick m initial t events := by
  obtain ⟨next,actual,path,matching,safe,related⟩ := wrapper_retire run context env tick held ram board state
  exact ⟨next,actual,.segment path,matching,safe,related⟩

attribute [local irreducible] affineCPU selectedCPU normalizedCPU negInput negOutput normalizedInput scaleCPU
  finalCPU affineTrace scaleTrace scaleEvents selectedTrace negateTrace negEvents normalizationTrace in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem retire_full {base : Addr} {c : Invocation base} {affine scaled initial : CPU}
    {affineEvents : List (List Access)}
    (path : AffineNative (affineCall c) (affineCPU c.cpu) affineEvents affine)
    (result : AffineResult (affineCall c) affine) (o : Outer c affine scaled)
    (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m initial)
    (held : BorrowAgreement (scope base c.cpu).protected c.cpu initial) :
    ∃ final actual,
      SailPath env (affineInverseBase base c.cpu) tick m initial
        (fullTrace c.cpu affine scaled affineEvents) final actual ∧
      StateAgrees final actual ∧ SystemRegistersAgree m final ∧
      BorrowAgreement (scope base c.cpu).protected (finalCPU scaled) actual := by
  obtain ⟨mid,out,saved,next,entryRun,child,matched,safe,related⟩ := retire_affine path env tick held ram board state
  have head : Realized c env tick m initial affine (affineTrace c.cpu ++ affineEvents) :=
    ⟨next,out,.append (.segment entryRun) child,matched,safe,related⟩
  have body : Realized c env tick m initial (finalCPU scaled)
      ((affineTrace c.cpu ++ affineEvents) ++
        (scaleTrace affine ++
        (scaleEvents affine ++
        (selectedTrace false scaled ++
        (negateTrace (selectedCPU false scaled) ++
        (negEvents scaled ++
        (selectedTrace true (negOutput scaled) ++
        (normalizationTrace (normalizedInput scaled) ++
        (observations leave (normalizedCPU (normalizedInput scaled))))))))))) := by
    apply join head board
    intro _ _ b st h
    apply join (wrapper_piece o.scalePrep (affine_context path result) env _ ram b st h) b
    intro _ _ b st h
    obtain ⟨n,r,retired,matched,safe,related⟩ := scale_retire o.scaleEntry o.scale env _ ram h b st
    apply join (show Realized c env _ _ _ scaled (scaleEvents affine) from
      ⟨n,r,.segment retired,matched,safe,related⟩) b
    intro _ _ b st h
    apply join (wrapper_piece o.selectX o.chooseX.ctx env _ ram b st h) b
    intro _ _ b st h
    apply join (wrapper_piece o.negPrep (o.chooseX.ctx.advance o.selectX) env _ ram b st h) b
    intro _ _ b st h
    obtain ⟨n,r,retired,matched,safe,related⟩ := neg_retire o.negEntry o.neg env _ ram h b st
    apply join (show Realized c env _ _ _ (negOutput scaled) (negEvents scaled) from
      ⟨n,r,.segment retired,matched,safe,related⟩) b
    intro _ _ b st h
    apply join (wrapper_piece o.selectY o.chooseY.ctx env _ ram b st h) b
    intro _ _ b st h
    apply join (wrapper_piece o.normal o.beforeNormal.ctx env _ ram b st h) b
    intro _ _ b st h
    exact wrapper_piece o.finish (o.beforeNormal.ctx.advance o.normal) env _ ram b st h
  simpa only [Realized,fullTrace,List.append_assoc] using body

end Crypto.BlsPsi2.RISCV64
