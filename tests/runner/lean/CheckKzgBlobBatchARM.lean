import Proofs.KzgVerifyBlobKzgProofBatch.ARMAccumulation
import Proofs.KzgVerifyBlobKzgProofBatch.ARMActiveCalls
import Proofs.KzgVerifyBlobKzgProofBatch.ARMActiveRow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMAdditionPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMAdditionSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMBuildPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcJoin
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallee
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerColumns
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerEntry
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerKey
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerLaunch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerRowStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerRows
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerStack
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerValidation
import Proofs.KzgVerifyBlobKzgProofBatch.ARMChallengeAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMChallengeFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMChallengeJourney
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCompact
import Proofs.KzgVerifyBlobKzgProofBatch.ARMContinue
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopyEntry
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopyReplay
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopySetup
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopyTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCountFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCountPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCountSaved
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCursor
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecision
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecisionFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecisionJourney
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecisionPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeCompute
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeLanding
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeTransfer
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeVisit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecoder
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecoderAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaFront
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaGrant
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaPointStage
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaPrep
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaReturn
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceBody
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceCanon
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceCanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceCursor
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceCycle
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceNeg
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceNegPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferencePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferencePlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceSum
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDigestEntry
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDigestGrant
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDigestMemory
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDigestPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDigestRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeInvoke
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeSerial
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeWalk
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceChecks
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceCode
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceEntry
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceGates
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceGrants
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceHeaders
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntrancePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntrancePath
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntrancePublic
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceRestore
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceReturn
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceSave
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceStep
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntryFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEqual
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvalPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvalStage
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvaluationEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvaluatorAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMExecutions
import Proofs.KzgVerifyBlobKzgProofBatch.ARMFPCR
import Proofs.KzgVerifyBlobKzgProofBatch.ARMFailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.ARMFlipFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMFlipFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMGate
import Proofs.KzgVerifyBlobKzgProofBatch.ARMGeneratorCopy
import Proofs.KzgVerifyBlobKzgProofBatch.ARMGeneratorMul
import Proofs.KzgVerifyBlobKzgProofBatch.ARMGeneratorPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMGeneratorPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHashCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderDomain
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderFirst
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderState
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitial
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeEntry
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeFinish
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeFront
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeLocations
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializePayload
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializePositions
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeSlots
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeStages
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeStep
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeStrides
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInterior
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInteriorLimit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMInvocation
import Proofs.KzgVerifyBlobKzgProofBatch.ARMJourney
import Proofs.KzgVerifyBlobKzgProofBatch.ARMJourneyLimit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMJourneyTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLastSum
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearAdvance
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearCallee
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearMemory
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearNative
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearNext
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearProgress
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearReset
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearStable
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearState
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopState
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoops
import Proofs.KzgVerifyBlobKzgProofBatch.ARMNativeFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMNativeSerial
import Proofs.KzgVerifyBlobKzgProofBatch.ARMObservations
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketAddFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketAmbient
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketBuild
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketCopy
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketCountOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketCountRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlipPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlipSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlipStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFront
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketGrants
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPad
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPadReplay
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPadSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPointPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPoints
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSaved
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSerial
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSetupArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSetupOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSetupStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketTwist
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPadFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPairFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPairGrant
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPairPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPairRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseStage
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParserAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPipeline
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlatform
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlatformScan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointFront
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointGrants
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointNative
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointProfiles
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointResult
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointReturn
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointStage
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMProfileBinding
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomBound
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomHash
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomReturn
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomRights
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomRound
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomSerial
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomStage
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReachedTables
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRealization
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordCycle
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordFinish
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordInside
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordMovement
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRecordSites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReduction
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReductionPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReductionSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReject
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectLink
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectRestore
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReplay
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnGrant
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnState
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnWords
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowBody
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowGate
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowMiddle
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowPrefix
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowSites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowSource
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedCopy
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedEntry
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedGate
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedLaunch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedPath
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedState
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSerializeFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMStatus
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSuccessOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSuccessRestore
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSuccessReturn
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSumJourney
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSumPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTailFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTailLaunch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTailState
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptBody
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptCopy
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptEncode
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptTransfer
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferBody
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferCode
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferFront
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferGrants
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferSaved
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferSetup
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTurnExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTurnRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTwistPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidateRows
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidated
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidation
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationCosts
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationJourney
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationLimit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationReach
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationRowLimit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationStack
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationSupport
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationTables
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightActual
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightCursor
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightCycle
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightFlow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightFrame
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightGrant
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightJourney
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightMemory
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightMul
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeighting
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightingPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWrapperSchedule
import Lean.Util.CollectAxioms

-- Supporting execution and reference lemmas for blob batches.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.amount_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Frame.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.challenge,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.evaluate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.stack_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.through,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.HashStart.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.HashStart.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.HashStart.output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Start.challenge,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Start.evaluate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.store_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.results,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.compact_image,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Decoder.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.all_sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.call_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.call_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.PrefixRun.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Prepared.eval,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Prepared.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Prepared.check,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.rejected_placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.Gate.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.Gate.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.Exit.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.valid,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.borrow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.aligned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.keeps_image,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.placed_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.placed_back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.guard_state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.back_state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.branch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Entry.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Entry.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Entry.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Stage.post,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Stage.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.AfterPoint.decode,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.placed_image,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.sequence,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Segment.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Segment.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Entry.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Entry.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Stage.post,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Stage.column,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Segment.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.gate_log,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.return_events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.execute_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.execute_back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Body.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Body.status,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Evaluator.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Evaluator.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.gateTrace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Parser.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.prepare_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Hashing.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Sites.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.first,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.rows,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.failure,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.from_start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.jump_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.progress,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Serializer.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Serializer.Site.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Serializer.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.Start.regions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.Start.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.Start.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.Start.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.pair_log,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.pair_step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Same.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.copy48_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.copied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup.Entry.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup.Entry.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup.Entry.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Cursor.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Cursor.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Cursor.Exit.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Cursor.Exit.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Body.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Body.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Sites.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Call.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Leg.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Support.progress,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Run.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Turn.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Turn.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.guard_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.exit_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Run.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.transfer_pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.domain_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.reset_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.metadata,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Setup.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Setup.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Entry.begin_loop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.log_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Entry.literal,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Entry.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.decoded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Entry.events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.Resources.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.Run.digest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.Run.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.execute,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.schedule,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.Site.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.paired_hash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.Run.returns,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.Returned.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.Site.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.Site.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.Site.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage.Complete.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomStage.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomStage.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomStage.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Run.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Run.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Site.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Site.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Site.keeps_digest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction.Site.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initial.Run.rejection,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initial.Run.success,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initial.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.exit_stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.same_stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply.stored,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Site.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Site.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Site.write,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.resume_state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Exit.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Exit.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Run.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Turn.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Turn.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.guard_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.head_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.jump_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Run.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Start.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.record,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.selected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.reset_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.test_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.seed_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Start.record,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.fetched,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.prepared,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.jump,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.request_entered,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.Layout.launch_args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Combination.Call.request_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Combination.Call.admission,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Combination.Call.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Combination.Call.realize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Combination.Call.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.Layout.dest_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.Layout.fill_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.Layout.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Advance.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.entry_pc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Continue.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.reset_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.reset_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Start.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.front_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Weighting.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Weighting.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.last_inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.last_pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.last,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Negative.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Canon.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Canon.kept,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Negative.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Setup.mid_result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.head_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Prepare.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Canonical.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Canonical.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Canonical.Site.completed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Negate.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Negate.Site.completed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Negate.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd.Effect.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul.Effect.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.GeneratorMul.limit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd.limit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MulSetup.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumSetup.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.indexed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MulSetup.generator,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MulSetup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MulRun.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumSetup.points,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumSetup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumRun.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.GenSetup.dest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.GenSetup.first,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.GenSetup.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.GenSetup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Accesses.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Accesses.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.front_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Site.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Site.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Site.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.selected_code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Accumulation.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Accumulation.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.copied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Body.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Setup.pair_mid,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Exit.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Exit.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.guarded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Turn.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.guard_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.jump_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Serial.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Serial.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.execute,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Setup.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Enter.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Front.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Front.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Front.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPoints.sum,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPoints.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPoints.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.copied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.Setup.join,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Setup.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Setup.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Start.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.pad_checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.zero_start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.pad_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.pad_linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.Start.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.Setup.dest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.Setup.first,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.Setup.second,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.Setup.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Decision.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Decision.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Setup.preserved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Setup.buffers_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Setup.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Setup.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pipeline.Support.after_init,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pipeline.Run.rejection,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pipeline.Support.success,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pipeline.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Capacity.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Capacity.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Length.agrees,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Length.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Length.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.block_exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.log_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Early.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Early.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Early.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Step.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Interior.Support.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Interior.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.log_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.Start.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Checks.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.advanced,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Checks.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Capacity.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Length.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Segment.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Capacity.segment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Length.segment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Early.segment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.EndState.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Segment.screen,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Public.capacity,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Public.compare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Public.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.keysCheck,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.proofsCheck,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.checks,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.ok,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Headers.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Headers.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Headers.compare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Headers.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Save.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Preserved.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Preserved.compare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Preserved.capacity,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Headers.expected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Headers.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Headers.fits,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.join,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Entry.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.savedLink,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Save.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Save.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Save.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Save.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.finish_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.payload_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.slots_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Step.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Keep.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.strides_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.payload_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.strides_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.slots_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.finish_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.fromEntry,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.route,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Front.next,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.pcAtLoop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.zero,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.payload,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.strides,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.slots,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey.Support.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.pointBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.parserBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.prepBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.gateBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.guardSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.jumpSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.rejectSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.fromZero,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.bodyBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initial.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pipeline.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Interior.exitSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Interior.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey.Support.paired,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey.Support.observed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.RowTrace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.RowLog.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.RandomStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initial.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Segment.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Weighting.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.PrepTrace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.BodyTrace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Accumulation.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPoints.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Decision.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pipeline.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Interior.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Journey.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.backGuard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.pointStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.parseStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.gateStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.bodyStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Support.returned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.documented,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.split,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.capturedStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.saveInputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.pairStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.localWrites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.preserve,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.contents,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.keyColumn,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.proofColumn,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.positions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.Access.entryProof,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance.parameters_of_capture,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.launch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.early,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Cursor.key,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Launch.cursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Cursor.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Cursor.fields,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.pointFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.parseFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.hashFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.evalFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Start.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Prepared.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Prepared.returnStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Stage.outside,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Stage.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Stage.outside,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Stage.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.afterParse,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.bodyEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.jumpEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.first_stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.contents,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.caller,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Epilogue.Reload.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Epilogue.Reload.unpublished,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.linkSlot,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.reloaded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success.Returned.reloaded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.source,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Source.parse,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Source.parsed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Source.hash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Source.proof,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Start.columns,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize.Setup.columns,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Preserves.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Preserves.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Preserves.stable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Preserves.next,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Stage.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Stage.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Tables.test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Tables.nextRow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.tables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.cursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.tables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Prepared.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.test_preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Tables.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Tables.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Tables.jump,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.parser,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.parsed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.hashInput,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.hashed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.evaluated,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.active,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.body,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.calc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.BranchAccess.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.resume,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.exitReady,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.point_live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Turn.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.countBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.indices,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.hashing,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.keyDecoder,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.proofDecoder,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.evaluator,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.stackEq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.parentStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Active.parserEntry,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Reached.sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.AccessPlan.validation,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.AccessPlan.validated,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.AccessPlan.short,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.AccessPlan.badRow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.AccessPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Stopped.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Stopped.observed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Leg.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Leg.kept,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Leg.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Run.stopped,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToRows.work,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToRows.body,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToRows.localSlot,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToRows.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.initial_fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.domain_fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.reset_fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header.Entry.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Fixed.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Preserves.baseRegs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.loop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.testMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.cursorMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Body.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Turn.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.fixedTables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Movement.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Movement.tables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Leg.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.headerMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Current.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Current.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Cycle.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Reached.cycle,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.savesCursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Inside.serialize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.afterTransfer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Current.count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Cycle.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Cycle.key,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Inside.proofCopy,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Leg.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Cycle.resume,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Reached.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.headerFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Inside.call,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Cycle.sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Written.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.hashStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reduceStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.hashAway,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reduceAway,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Written.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reduceFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reduceEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.hashEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.randomFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.hashFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.hashCursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reductionFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reducedFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.savesBuffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Transfer.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Leg.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Run.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.initialBuffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.Run.cursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.written,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.grant,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.hashMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reduceMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.reduceStart,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.RandomPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records.randomMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToRows.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.TranscriptPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.TranscriptPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.TranscriptPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Guard.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Start.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Start.launch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Start.changed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Exit.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Position.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Position.pointer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Exit.pointer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Position.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Reached.position,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Position.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.testMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Site.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.cursorMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Turn.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.productFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.childRegisters,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Site.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Run.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Reached.values,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.testValues,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.actual,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.returning,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Position.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.MulAccess.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.grant,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.Run.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.pgAddress,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.StartAccess.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Start.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.enteredStable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.Stable.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.frontStable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.backStable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs.launchStable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.stable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Continue.products,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Continue.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Advance.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Advance.products,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Weighting.beforeProducts,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Weighting.beforeSecond,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Weighting.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.beginLoop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Step.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Current.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Current.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Current.size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Current.layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.WeightPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.WeightPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.WeightPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Canon.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Prepare.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Access.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.NegAccess.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.CanonAccess.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Plan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.testFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Plan.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.canonicalHeld,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Front.restored,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta.Negative.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Held.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Passed.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Held.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Current.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.GeneratorAccess.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.GenSetup.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.GenSetup.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Access.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Site.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.selectHeld,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Accesses.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport.Site.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Body.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.BodyAccess.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.restored,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.savedHeld,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Access.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MulGrant.available,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumGrant.available,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MulRun.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumRun.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MultiplyAt.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.AddAt.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.MulRun.pc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumRun.pc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Run.live,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.cursorMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Turn.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Turn.position,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Reached.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.returning,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.BodyAccess.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.StartAccess.lastSite,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Site.lastStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.lastEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage.Run.lastMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.SumPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.SumPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.SumPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Base.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Current.base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Accumulation.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Accumulation.Run.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail.Packet.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Setup.afterCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Setup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Setup.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.Access.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Run.returned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Enter.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.Front.packetStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.AddAt.packet,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront.SumRun.packet,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Access.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Front.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Front.flipStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketFront.Front.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPoints.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPoints.Run.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.copiedPC,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketBuild.Run.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.Grants.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad.Start.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.Setup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketTwist.Setup.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.TranscriptPlan.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.DecisionPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.DecisionPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.DecisionPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Decision.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Decision.Run.published,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Setup.stackAtCall,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Run.published,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.Grants.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToSeed.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToReturn.link,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToReturn.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Plan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Complete.observed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.Stopped.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation.ToReturn.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.wrapper,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Memory.rights,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.screen,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Flow.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Flow.wrapper,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Flow.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.parse,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.validate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.throughParser,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.parsed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.amountAccess,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.amountFlow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.arrange,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.Resumed.negation,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Flip.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.sha,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.hash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.evaluate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.row,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.validation,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.serial,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.resume,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.negateScalar,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.canonicalScalar,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.prepareDifference,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.copyBlock,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.copyGenerator,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.differenceBody,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.differenceJump,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.differences,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.accumulate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.combination,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.weighting,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.CombinationSchedule.execute,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.mulPoint,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.addPoint,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.randomHash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.randomReduce,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.Hash.rights,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.randomRound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.shaLinked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash.reduced,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.encoding,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.transfer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.record,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.transcript,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.multiply,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.weights,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.seed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.finishBatch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.pairing,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.decision,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.publish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.flipRun,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.flipEntry,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.initial,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.interior,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.journey,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.executions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.packetCopy,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.packetTwist,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.packetPoints,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.packet,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Binding.installed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Binding.sharedSHA,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.liveEnd,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.rejectionLive,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.journeyLive,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Call.code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.liveExecutions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Call.realize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Call.paired,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.certificate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.platform,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.combinationFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Callee.preservesFPCR,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Scheduled.preservesFPCR,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.kzg_verify_blob_kzg_proof_batch.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
