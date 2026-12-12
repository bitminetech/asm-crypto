import Proofs.BlsKeyValidatePoint.RISCVFinalize
import Proofs.BlsKeyValidatePoint.RISCVFinite

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.AES128CTR.RISCV64 (observations runDecoded observations_length)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic callerBytes readPoint)
open Crypto.BlsG1InSubgroup.RISCV64 (RunInput boolWord)

def instructionBound : Nat :=
  BlsG1Uncompress.RISCV64.instructionBound + BlsG1InSubgroup.RISCV64.callCount + 187

theorem Path.input_subgroup {base : Addr} {initial before s : CPU}
    {env : MemorySchedule (scopeAt base initial).protected} {tick : Nat}
    {m n : Machine} {events : List (List Access)} {point : BlsG1Neg.Point}
    (path : Path (scopeAt base initial) env tick m initial events n s)
    (h : Resources base initial) (entered : SubgroupEntered base initial before s)
    (sp : before.reg 2#5 = initial.reg 2#5 - 272#64)
    (state : Pending base initial s)
    (readPoint : readPoint s.mem (pointSlot initial).base = point)
    (parsed : BlsG1Uncompress.reference (callerBytes initial) = some point)
    (board : ScalarBoard m) :
    RunInput (subgroupBase base) s (restrictSchedule env (subgroup_inclusion h entered sp).1)
      n (BlsG1Double.decode point) :=
  subgroup_run_admission h.memory h.subgroup entered sp
    (fun p hit => state.outside p (.inl (.inr (.inr (.inl hit))))
      (fun stk => h.separated p (.inl stk) (.inr (.inr (.inl hit)))))
    (fun p stk hit => h.separated p (.inl stk) (.inr (.inr (.inl hit))))
    (path.read_stack h.memory.readStack) (path.write_stack h.memory.writeStack) readPoint parsed
    (fun p hit => h.ram p ((subgroup_inclusion h entered sp).1 p hit))
    (board.of_system path.system) path.state

theorem retire_pair {base : Addr} {s t : CPU}
    {envS : MemorySchedule (scopeAt base s).protected} {envT : MemorySchedule (scopeAt base t).protected}
    {m n : Machine} (pcS : s.pc = base) (pcT : t.pc = base)
    (hS : Resources base s) (hT : Resources base t) (same : SamePublic s t)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m s) (stateT : StateAgrees n t) :
    ∃ events mOut nOut u v, events.length ≤ instructionBound ∧
      Path (scopeAt base s) envS 0 m s events mOut u ∧
      Path (scopeAt base t) envT 0 n t events nOut v ∧ Result base s u ∧ Result base t v := by
  obtain ⟨m₀,u₀,launchS,state₀S,system₀S,agree₀S,owned₀S⟩ :=
    retire_parser_launch (env := envS) (tick := 0) pcS hS boardS stateS
  obtain ⟨n₀,v₀,launchT,state₀T,system₀T,agree₀T,owned₀T⟩ :=
    retire_parser_launch (env := envT) (tick := 0) pcT hT boardT stateT
  let first := observations parserLaunch s
  have trace₀ := parser_launch_public (pcS.trans pcT.symm) same.stack
  rw [← trace₀] at launchT owned₀T
  have pre₀S : Path (scopeAt base s) envS 0 m s first m₀ u₀ := ⟨launchS,state₀S,system₀S,owned₀S⟩
  have pre₀T : Path (scopeAt base t) envT 0 n t first n₀ v₀ := ⟨launchT,state₀T,system₀T,owned₀T⟩
  have callS := parser_call_resources hS.memory hS.parser hS.parserBorrow (launch_parser_effect pcS) agree₀S
  have callT := parser_call_resources hT.memory hT.parser hT.parserBorrow (launch_parser_effect pcT) agree₀T
  obtain ⟨parsed,m₁,n₁,u₁,v₁,parserCount,parserS,parserT,parsedS,parsedT⟩ :=
    retire_parser_pair callS callT same hS.ram hT.ram envS envT first.length
      (boardS.of_system system₀S) (boardT.of_system system₀T) state₀S state₀T
  obtain ⟨parsePathS,exitS⟩ := parser_exit hS.memory callS (pending_launch hS.memory pcS agree₀S) parserS parsedS
  obtain ⟨parsePathT,exitT⟩ := parser_exit hT.memory callT (pending_launch hT.memory pcT agree₀T) parserT parsedT
  let afterParse := first ++ parsed
  have pre₁S : Path (scopeAt base s) envS 0 m s afterParse m₁ u₁ := pre₀S.append (by simpa only [Nat.zero_add] using parsePathS)
  have pre₁T : Path (scopeAt base t) envT 0 n t afterParse n₁ v₁ := pre₀T.append (by simpa only [Nat.zero_add] using parsePathT)
  obtain ⟨m₂,u₂,guardS,atGuardS,holdS,pointS⟩ :=
    retire_parser_dispatch (env := envS) (tick := afterParse.length) exitS hS
      (boardS.of_system pre₁S.system) pre₁S.state
  obtain ⟨n₂,v₂,guardT,atGuardT,holdT,pointT⟩ :=
    retire_parser_dispatch (env := envT) (tick := afterParse.length) exitT hT
      (boardT.of_system pre₁T.system) pre₁T.state
  have guardTrace := routes_public (exitS.pc.trans exitT.pc.symm)
  rw [← guardTrace] at guardT
  let second := afterParse ++ observations [parserGuard] u₁
  have pre₂S : Path (scopeAt base s) envS 0 m s second m₂ u₂ := pre₁S.append (by simpa only [Nat.zero_add] using guardS)
  have pre₂T : Path (scopeAt base t) envT 0 n t second n₂ v₂ := pre₁T.append (by simpa only [Nat.zero_add] using guardT)
  have firstCount : first.length = 18 := by dsimp only [first]; rw [observations_length]; decide +kernel
  have secondCount : second.length = 19 + parsed.length := by
    simp only [second,afterParse,List.length_append,observations_length,List.length_singleton]
    change first.length + parsed.length + 1 = _
    omega
  have sameDecode := congrArg BlsKeyValidatePoint.reference same.bytes
  have sameParse := congrArg BlsG1Uncompress.reference same.bytes
  cases parse : BlsG1Uncompress.reference (callerBytes s) with
  | none =>
    have parseT := sameParse.symm.trans parse
    have badS : BlsKeyValidatePoint.reference (callerBytes s) = none := by rw [reference_compose,parse]; rfl
    have badT := sameDecode.symm.trans badS
    have statusS : u₁.reg 10#5 = 10#64 := by simp [exitS.status,BlsG1Uncompress.status,parse]
    have statusT : v₁.reg 10#5 = 10#64 := by simp [exitT.status,BlsG1Uncompress.status,parseT]
    have targetS : u₂.pc = base + 138#64 := by simpa [statusS] using atGuardS
    have targetT : v₂.pc = base + 138#64 := by simpa [statusT] using atGuardT
    obtain ⟨tail,mOut,nOut,u,v,tailCount,tailS,tailT,outS,outT⟩ :=
      retire_reject_pair (envS := envS) (envT := envT) (tick := second.length) hS hT same targetS targetT holdS holdT badS badT
        (pre₂S.read_stack hS.memory.readStack) (pre₂T.read_stack hT.memory.readStack)
        (boardS.of_system pre₂S.system) (boardT.of_system pre₂T.system) pre₂S.state pre₂T.state
    refine ⟨second ++ tail,mOut,nOut,u,v,?_,pre₂S.append (by simpa only [Nat.zero_add] using tailS),pre₂T.append (by simpa only [Nat.zero_add] using tailT),outS,outT⟩
    rw [List.length_append,secondCount,instructionBound]
    omega
  | some p =>
    have parseT := sameParse.symm.trans parse
    have statusS : u₁.reg 10#5 = 0#64 := by simp [exitS.status,BlsG1Uncompress.status,parse]
    have statusT : v₁.reg 10#5 = 0#64 := by simp [exitT.status,BlsG1Uncompress.status,parseT]
    have launchPcS : u₂.pc = base + 40#64 := by simpa [statusS] using atGuardS
    have launchPcT : v₂.pc = base + 40#64 := by simpa [statusT] using atGuardT
    obtain ⟨mChecked,uChecked,checkS,atCheckS,checkedS,checkPointS⟩ := retire_finite
      (env := envS) (tick := second.length) launchPcS holdS hS (pre₂S.read_stack hS.memory.readStack)
      (pointS p parse) (boardS.of_system pre₂S.system) pre₂S.state
    obtain ⟨nChecked,vChecked,checkT,atCheckT,checkedT,checkPointT⟩ := retire_finite
      (env := envT) (tick := second.length) launchPcT holdT hT (pre₂T.read_stack hT.memory.readStack)
      (pointT p parseT) (boardT.of_system pre₂T.system) pre₂T.state
    have checkTrace := scan_public (launchPcS.trans launchPcT.symm) (by rw [holdS.stack, holdT.stack, same.stack])
    rw [← checkTrace] at checkT
    let checkedEvents := second ++ (scanEvents u₂ ++ guardEvents base)
    have checkedPathS : Path (scopeAt base s) envS 0 m s checkedEvents mChecked uChecked :=
      pre₂S.append (by simpa only [Nat.zero_add] using checkS)
    have checkedPathT : Path (scopeAt base t) envT 0 n t checkedEvents nChecked vChecked :=
      pre₂T.append (by simpa only [Nat.zero_add] using checkT)
    have checkedCount : checkedEvents.length = 53 + parsed.length := by
      simp only [checkedEvents, List.length_append, secondCount, scan_length, guardEvents, List.length_singleton]
      omega
    by_cases isFinite : finite p = true
    · have finitePcS : uChecked.pc = base + 68#64 := by simpa [isFinite] using atCheckS
      have finitePcT : vChecked.pc = base + 68#64 := by simpa [isFinite] using atCheckT
      obtain ⟨m₃,u₃,groupLaunchS,enterS,hold₃S,read₃S⟩ := retire_subgroup_dispatch (env := envS)
        (tick := checkedEvents.length) finitePcS checkedS hS (boardS.of_system checkedPathS.system) checkedPathS.state
      obtain ⟨n₃,v₃,groupLaunchT,enterT,hold₃T,read₃T⟩ := retire_subgroup_dispatch (env := envT)
        (tick := checkedEvents.length) finitePcT checkedT hT (boardT.of_system checkedPathT.system) checkedPathT.state
      have enterTrace := subgroup_launch_public (finitePcS.trans finitePcT.symm)
        (by rw [checkedS.stack,checkedT.stack,same.stack])
      rw [← enterTrace] at groupLaunchT
      let third := checkedEvents ++ observations subgroupLaunch uChecked
      have pre₃S : Path (scopeAt base s) envS 0 m s third m₃ u₃ := checkedPathS.append (by simpa only [Nat.zero_add] using groupLaunchS)
      have pre₃T : Path (scopeAt base t) envT 0 n t third n₃ v₃ := checkedPathT.append (by simpa only [Nat.zero_add] using groupLaunchT)
      have point₃S := read₃S.trans checkPointS
      have point₃T := read₃T.trans checkPointT
      have groupInS := pre₃S.input_subgroup hS enterS checkedS.stack hold₃S point₃S parse boardS
      have groupInT := pre₃T.input_subgroup hT enterT checkedT.stack hold₃T point₃T parseT boardT
      obtain ⟨group,m₄,n₄,u₄,v₄,groupCount,groupPathS,groupPathT,groupOutS,groupOutT⟩ :=
        retire_actual_subgroup_pair (tick := third.length) hS hT same enterS enterT checkedS.stack checkedT.stack hold₃S hold₃T
          point₃S point₃T groupInS groupInT
      let afterGroup := third ++ group
      have pre₄S : Path (scopeAt base s) envS 0 m s afterGroup m₄ u₄ := pre₃S.append (by simpa only [Nat.zero_add] using groupPathS)
      have pre₄T : Path (scopeAt base t) envT 0 n t afterGroup n₄ v₄ := pre₃T.append (by simpa only [Nat.zero_add] using groupPathT)
      obtain ⟨m₅,u₅,flagS,atFlagS,hold₅S,scratch₅S⟩ := retire_flag_dispatch (env := envS)
        (tick := afterGroup.length) groupOutS.pc groupOutS.pending hS (pre₄S.read_stack hS.memory.readStack)
        (boardS.of_system pre₄S.system) pre₄S.state
      obtain ⟨n₅,v₅,flagT,atFlagT,hold₅T,scratch₅T⟩ := retire_flag_dispatch (env := envT)
        (tick := afterGroup.length) groupOutT.pc groupOutT.pending hT (pre₄T.read_stack hT.memory.readStack)
        (boardT.of_system pre₄T.system) pre₄T.state
      have flagTrace := subgroup_routes_public (groupOutS.pc.trans groupOutT.pc.symm)
        (by rw [groupOutS.pending.stack,groupOutT.pending.stack,same.stack])
      rw [← flagTrace] at flagT
      let fourth := afterGroup ++ observations [subgroupFlag,subgroupGuard] u₄
      have pre₅S : Path (scopeAt base s) envS 0 m s fourth m₅ u₅ := pre₄S.append (by simpa only [Nat.zero_add] using flagS)
      have pre₅T : Path (scopeAt base t) envT 0 n t fourth n₅ v₅ := pre₄T.append (by simpa only [Nat.zero_add] using flagT)
      have fourthCount : fourth.length = 58 + parsed.length + group.length := by
        have a : (observations subgroupLaunch uChecked).length = 3 := by rw [observations_length]; decide +kernel
        have b : (observations [subgroupFlag,subgroupGuard] u₄).length = 2 := by rw [observations_length]; rfl
        simp only [fourth,afterGroup,third,List.length_append,checkedCount,a,b]
        omega
      have refS : BlsKeyValidatePoint.reference (callerBytes s) = (some p).filter BlsG1InSubgroup.reference := by
        simp [reference_compose, parse, Option.filter, isFinite]
      cases accept : BlsG1InSubgroup.reference p with
      | false =>
        have badS : BlsKeyValidatePoint.reference (callerBytes s) = none := by simp [refS,accept]
        have badT := sameDecode.symm.trans badS
        have targetS : u₅.pc = base + 138#64 := by simpa [groupOutS.flag,accept,boolWord] using atFlagS
        have targetT : v₅.pc = base + 138#64 := by simpa [groupOutT.flag,accept,boolWord] using atFlagT
        obtain ⟨tail,mOut,nOut,u,v,tailCount,tailS,tailT,outS,outT⟩ :=
          retire_reject_pair (envS := envS) (envT := envT) (tick := fourth.length) hS hT same targetS targetT hold₅S hold₅T badS badT
            (pre₅S.read_stack hS.memory.readStack) (pre₅T.read_stack hT.memory.readStack)
            (boardS.of_system pre₅S.system) (boardT.of_system pre₅T.system) pre₅S.state pre₅T.state
        refine ⟨fourth ++ tail,mOut,nOut,u,v,?_,pre₅S.append (by simpa only [Nat.zero_add] using tailS),pre₅T.append (by simpa only [Nat.zero_add] using tailT),outS,outT⟩
        rw [List.length_append,fourthCount,instructionBound,groupCount]
        omega
      | true =>
        have goodS : BlsKeyValidatePoint.reference (callerBytes s) = some p := by simp [refS,accept]
        have goodT := sameDecode.symm.trans goodS
        have targetS : u₅.pc = base + 82#64 := by simpa [groupOutS.flag,accept,boolWord] using atFlagS
        have targetT : v₅.pc = base + 82#64 := by simpa [groupOutT.flag,accept,boolWord] using atFlagT
        obtain ⟨tail,mOut,nOut,u,v,tailCount,tailS,tailT,outS,outT⟩ :=
          retire_accept_pair (envS := envS) (envT := envT) (tick := fourth.length) hS hT same targetS targetT hold₅S hold₅T goodS goodT
            (scratch₅S.trans groupOutS.scratch) (scratch₅T.trans groupOutT.scratch)
            (pre₅S.read_stack hS.memory.readStack) (pre₅T.read_stack hT.memory.readStack)
            (fun p hit => (pre₅S.run.grants p (.inr (.inr hit))).1.trans (hS.memory.writeOutput p hit))
            (fun p hit => (pre₅T.run.grants p (.inr (.inr hit))).1.trans (hT.memory.writeOutput p hit))
            (boardS.of_system pre₅S.system) (boardT.of_system pre₅T.system) pre₅S.state pre₅T.state
        refine ⟨fourth ++ tail,mOut,nOut,u,v,?_,pre₅S.append (by simpa only [Nat.zero_add] using tailS),pre₅T.append (by simpa only [Nat.zero_add] using tailT),outS,outT⟩
        rw [List.length_append,fourthCount,instructionBound,groupCount]
        omega

    · have rejectPcS : uChecked.pc = base + 138#64 := by simpa [isFinite] using atCheckS
      have rejectPcT : vChecked.pc = base + 138#64 := by simpa [isFinite] using atCheckT
      have badS : reference (callerBytes s) = none := by simp [reference_compose, parse, isFinite]
      have badT := sameDecode.symm.trans badS
      obtain ⟨tail,mOut,nOut,u,v,tailCount,tailS,tailT,outS,outT⟩ :=
        retire_reject_pair (envS := envS) (envT := envT) (tick := checkedEvents.length)
          hS hT same rejectPcS rejectPcT checkedS checkedT badS badT
          (checkedPathS.read_stack hS.memory.readStack) (checkedPathT.read_stack hT.memory.readStack)
          (boardS.of_system checkedPathS.system) (boardT.of_system checkedPathT.system)
          checkedPathS.state checkedPathT.state
      refine ⟨checkedEvents ++ tail,mOut,nOut,u,v,?_,
        checkedPathS.append (by simpa only [Nat.zero_add] using tailS),
        checkedPathT.append (by simpa only [Nat.zero_add] using tailT),outS,outT⟩
      rw [List.length_append,checkedCount,instructionBound]
      omega

#print axioms retire_pair

end Crypto.BlsKeyValidatePoint.RISCV64
