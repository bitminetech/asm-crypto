import Proofs.KzgVerifyBlobKzgProofBatch.RISCVAccumulation
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVActiveCalls
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVActiveRow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVAdditionPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVAdditionSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVBuildPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcJoin
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallee
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerColumns
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerEntry
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerKey
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerLaunch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerRowStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerRows
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerStack
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerValidation
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVChallengeAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVChallengeFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVChallengeJourney
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVContinue
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopyEntry
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopyReplay
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopySetup
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopyTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCountFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCountPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCountSaved
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCursor
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecision
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecisionFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecisionJourney
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecisionPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeCompute
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeLanding
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeTransfer
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeVisit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecoder
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecoderAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaFront
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaGrant
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPointStage
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPrep
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaReturn
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceBody
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceCanon
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceCanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceCursor
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceCycle
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceExit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceNeg
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceNegPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferencePair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferencePlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceRun
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceSum
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestEntry
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestGrant
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestMemory
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeInvoke
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodePair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeSerial
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEncodeWalk
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceChecks
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceCode
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceEntry
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceGates
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceGrants
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceHeaders
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntrancePair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntrancePath
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntrancePublic
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceRestore
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceReturn
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceSave
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceStep
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntryFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEqual
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvalPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvalStage
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvaluationEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvaluatorAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVExecutions
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVFailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVFlipFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVFlipFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGate
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGeneratorCopy
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGeneratorMul
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGeneratorPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGeneratorPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHashCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderDomain
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderFirst
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderState
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitial
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeEntry
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeFinish
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeFront
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeLocations
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializePair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializePayload
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializePositions
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeRun
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeSlots
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeStages
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeStep
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeStrides
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInterior
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInteriorLimit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInvocation
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVJourney
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVJourneyLimit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVJourneyTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLastSum
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearAdvance
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearCallee
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearMemory
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearNative
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearNext
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearProgress
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearReset
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearStable
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearState
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopState
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopVisit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoops
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVNativeFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVNativeSerial
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVObservations
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketAddFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketAmbient
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketBuild
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketCopy
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketCountOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketCountRun
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlipPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlipSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlipStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFront
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketGrants
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPad
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPadReplay
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPadSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPointPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPoints
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSaved
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSerial
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSetupArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSetupOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSetupStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketTwist
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPadFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPairFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPairGrant
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPairPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPairRun
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseStage
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParserAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPipeline
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPlatform
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointFront
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointGrants
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointNative
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointProfiles
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointResult
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointReturn
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSetupArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSetupOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSetupStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointStage
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPost
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVProfileBinding
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomBound
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomHash
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomReturn
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomRights
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomRound
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomSerial
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomStage
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReachedTables
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRealization
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordCycle
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordExit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordFinish
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordInside
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordMovement
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordSites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReduction
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReductionPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReductionSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReject
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRejectRestore
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReplay
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnGrant
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnState
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnWords
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowBody
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowGate
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowMiddle
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowPairFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowPrefix
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowSites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowSource
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedCopy
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedCursor
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedEntry
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedGate
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedLaunch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedPath
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedState
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSerializeFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVStatus
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSuccessOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSuccessRestore
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSuccessReturn
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSumJourney
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSumPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTailFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTailLaunch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTailState
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptBody
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptCopy
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptEncode
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptLeg
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptRun
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptTransfer
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferBody
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferCode
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferFront
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferGrants
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferSaved
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferSetup
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTurnExit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTurnRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTwistPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidateRows
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidated
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidation
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationCosts
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationExit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationJourney
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationLimit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationReach
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationRowLimit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationRun
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationStack
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationSupport
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationTables
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVVisitRow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightActual
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightCursor
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightCycle
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightExit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightFlow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightFrame
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightGrant
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightJourney
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightMemory
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightMul
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightOps
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightRegisters
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightRun
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeighting
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightingPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWrapperSchedule
import Lean.Util.CollectAxioms

-- Supporting execution and reference lemmas for blob batches.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Frame.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.challenge,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.evaluate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.EvalStart.stack_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.EvalStart.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.EvalStart.output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.EvalStart.through,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.HashStart.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.HashStart.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.HashStart.output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.EvalStart.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Start.challenge,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Start.evaluate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.granted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Site.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Site.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation.Site.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation.Site.results,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Decoder.source,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Decoder.sp,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Decoder.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls.all_sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls.call_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls.call_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation.Site.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation.Site.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.PrefixRun.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Prepared.eval,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Prepared.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Prepared.check,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.rejected_placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.Gate.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.Gate.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.Exit.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Args.valid,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Args.borrow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Args.aligned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Args.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.granted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Guard.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Guard.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Guard.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Back.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Back.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Back.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Back.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.placed_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.placed_back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.guard_state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.back_state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.branch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Entry.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Entry.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Entry.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Stage.post,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Stage.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.AfterPoint.decode,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Placed.keeps_code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Placed.fragment_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.sequence,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Segment.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Segment.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Entry.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Entry.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Stage.post,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Stage.column,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Segment.resume,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.gate_log,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.return_events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.fetch_loaded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Replay.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.CodeLoadedAt.after_step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Replay.keeps_code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.fragment_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.execute_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.execute_back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Body.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Body.status,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Evaluator.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Evaluator.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.gateTrace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Parser.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.prepare_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Hashing.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Sites.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Guard.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Guard.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Guard.first,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.Back.rows,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.failure,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.from_start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.jump_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.progress,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Serializer.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Serializer.Site.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Serializer.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.granted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Start.regions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Start.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Start.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Start.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.grants,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Start.prefix_copy,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Start.path,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.copy_block_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.copy_prefix,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.copied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup.Entry.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup.Entry.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup.Entry.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Cursor.Exit.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Cursor.Exit.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Body.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Body.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Sites.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Call.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Leg.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Support.progress,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Run.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Turn.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Turn.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.guard_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.exit_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Run.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.transfer_pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.count_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.domain_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.reset_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.metadata,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Setup.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Setup.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Entry.begin_loop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.log_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Entry.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.decoded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.granted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.Resources.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.Run.digest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.Run.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.sha_relocated,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.execute_hash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.schedule,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage.Site.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage.paired_hash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.Run.returns,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.Returned.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage.Site.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage.Site.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage.Site.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage.Complete.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomStage.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomStage.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomStage.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Run.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Run.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Site.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Site.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Site.keeps_digest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction.Site.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initial.Run.rejection,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initial.Run.success,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initial.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.exit_stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.same_stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.stored,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Site.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Site.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Site.write,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Reload.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.resume_state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Exit.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Exit.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Run.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Turn.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Turn.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.guard_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.head_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.jump_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Run.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.tick_fields,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.written,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.cursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.record,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.selected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.reset_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.test_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.seed_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.path,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.selectOps_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.cycleOps_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.reset_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.cycle_log_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.middle_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.tail_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.fetched,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.prepared,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.jump,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.request_entered,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.Layout.launch_args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Combination.Call.request_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Combination.Call.admission,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Combination.Call.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Combination.Call.realize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Combination.Call.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.Layout.dest_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.Layout.fill_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.Layout.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Advance.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.entry_pc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Continue.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.reset_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.reset_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Start.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.front_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Weighting.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Weighting.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.last_inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.last_pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Run.last,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Negative.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Canon.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Canon.kept,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Negative.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Setup.mid_result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.head_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Prepare.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Canonical.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Canonical.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Canonical.Site.completed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Negate.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Negate.Site.completed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Negate.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointAdd.Effect.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointAdd.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointAdd.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointAdd.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul.Effect.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.GeneratorMul.limit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointAdd.limit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MulSetup.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumSetup.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.indexed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MulSetup.generator,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MulSetup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MulRun.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumSetup.points,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumSetup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumRun.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.GenSetup.dest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.GenSetup.first,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.GenSetup.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.GenSetup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.permitted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Accesses.loop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Accesses.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Accesses.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.front_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Site.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Site.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Site.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.selected_code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Accumulation.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Accumulation.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.copied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Body.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Setup.pair_mid,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Exit.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.guard_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Exit.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Support.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.guarded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Turn.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.guard_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.jump_count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Site.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Serial.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Serial.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.execute,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Setup.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Enter.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Front.keeps,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Front.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Front.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints.sum,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.Start.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.copied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.Setup.join,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Setup.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Setup.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Start.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.pad_checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.zero_start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.pad_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.stageCode,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.pad_loop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.pad_linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.pad_same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.Start.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.Setup.dest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.Setup.first,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.Setup.second,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.Setup.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Decision.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Decision.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Setup.preserved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Setup.buffers_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Setup.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Setup.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pipeline.Support.after_init,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pipeline.Run.rejection,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pipeline.Support.success,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pipeline.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Capacity.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Capacity.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Length.agrees,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Length.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Length.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.block_exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Early.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Early.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Early.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Step.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Interior.Support.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Interior.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success.Start.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Checks.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.advanced,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Checks.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Capacity.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Length.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Segment.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Capacity.segment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Length.segment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Early.segment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.EndState.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Segment.screen,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Public.capacity,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Public.compare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Public.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.keysCheck,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.proofsCheck,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.checks,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.ok,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Headers.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Headers.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Headers.compare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Headers.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Save.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Preserved.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Preserved.compare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Preserved.capacity,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Headers.expected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Headers.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Headers.fits,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.join,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Entry.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.savedLink,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Save.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Save.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Save.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Save.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.finish_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.payload_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.slots_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Step.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Step.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Keep.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.strides_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Step.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.fromEntry,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.route,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Front.next,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Front.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.pcAtLoop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.zero,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.payload,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.strides,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.slots,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey.Support.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey.Support.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.pointBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.parserBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.prepBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.gateBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.guardSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.jumpSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.rejectSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.fromZero,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.bodyBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initial.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pipeline.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Interior.exitSize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Interior.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey.Support.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey.Support.paired,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey.Support.observed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.RowTrace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.RowLog.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.RandomStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initial.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Segment.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Weighting.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.PrepTrace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.BodyTrace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Accumulation.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Decision.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pipeline.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Interior.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Journey.Trace.observationCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.pointStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.parseStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.gateStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.bodyStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Support.returned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.documented,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.split,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.capturedStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.saveInputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.release,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.pairStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.localWrites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.preserve,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.contents,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.keyColumn,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.proofColumn,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.positions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.Access.entryProof,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance.parameters_of_capture,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.public,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.launch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.early,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Cursor.key,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Launch.cursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Cursor.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Cursor.fields,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.pointFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.parseFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.hashFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.evalFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Start.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Prepared.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Prepared.returnStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Stage.outside,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Stage.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Stage.outside,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Stage.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.afterParse,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.bodyEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.jumpEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.first_stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.contents,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.caller,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Epilogue.Reload.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Epilogue.Reload.unpublished,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.reloaded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success.Returned.reloaded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.source,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Source.parse,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Source.parsed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Source.hash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Source.proof,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Start.columns,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize.Setup.columns,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Preserves.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Preserves.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Preserves.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Preserves.next,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Stage.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Stage.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Tables.test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Tables.nextRow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.tables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.cursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.tables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate.Prepared.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.test_preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Tables.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Tables.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Tables.jump,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.parser,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.parsed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.hashInput,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.hashed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.evaluated,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.active,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.body,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.calc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.BranchAccess.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.resume,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.exitReady,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Turn.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.countBound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.indices,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.hashing,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.keyDecoder,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.proofDecoder,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.evaluator,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.stackEq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.parentStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Active.parserEntry,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Reached.sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.AccessPlan.validation,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.AccessPlan.validated,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.AccessPlan.short,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.AccessPlan.badRow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.AccessPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Stopped.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Stopped.observed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Leg.preserves,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Leg.kept,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Leg.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Run.stopped,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToRows.work,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToRows.body,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToRows.localSlot,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToRows.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.initial_fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.domain_fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.reset_fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.count_fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header.Entry.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Fixed.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Preserves.baseRegs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.testMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.cursorMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Body.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Turn.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.fixedTables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Movement.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Movement.tables,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Leg.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.headerMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Current.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Current.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Cycle.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Reached.cycle,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Current.localWord,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Inside.serialize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.afterTransfer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Current.count,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Cycle.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Cycle.key,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Inside.proofCopy,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Current.slot,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reload,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.reload,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Transfer.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Cycle.resume,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.headerFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Inside.call,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Cycle.sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Written.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.hashStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reduceStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.hashAway,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reduceAway,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Written.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reduceFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reduceEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.hashEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.randomFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.hashFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.hashCursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reductionFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reducedFixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.Run.cursor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.written,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.grant,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.hashMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reduceMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.reduceStart,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.RandomPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records.randomMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToRows.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.TranscriptPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.TranscriptPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.TranscriptPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Guard.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.launch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.keepInitial,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.keepCopies,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.keepReset,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Start.changed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Position.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Position.pointer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Exit.pointer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Position.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Reached.position,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Position.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.resumeFalse,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.testMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Site.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.cursorMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Turn.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.productFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Site.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs.fixed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.childRegisters,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Site.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.childStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.stackSpace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Reached.values,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.testValues,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.actual,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.returning,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.Position.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.MulAccess.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.grant,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.pgAddress,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.StartAccess.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Start.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Run.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.Stable.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.frontStable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.backStable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs.launchStable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Run.stable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Continue.products,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Continue.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Advance.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Advance.products,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Weighting.beforeProducts,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Weighting.beforeSecond,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Weighting.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.beginLoop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Step.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Current.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Current.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Current.size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Current.layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.WeightPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.WeightPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.WeightPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Canon.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Prepare.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Access.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.NegAccess.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.CanonAccess.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Plan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.testFrame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Plan.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.stack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.canonicalHeld,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Front.restored,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta.Negative.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Held.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Passed.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Held.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Current.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.GeneratorAccess.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.GenSetup.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.GenSetup.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Access.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.selectHeld,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Accesses.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport.Site.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Body.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.BodyAccess.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.child,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.restored,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.savedHeld,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Access.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MulGrant.available,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumGrant.available,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MulRun.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumRun.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MultiplyAt.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.AddAt.site,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.MulRun.pc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumRun.pc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.cursorMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Turn.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Turn.position,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Reached.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.Run.movement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.guard,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.counterSlot,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.returning,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.BodyAccess.begin,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.StartAccess.lastSite,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Site.lastStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Run.lastEffect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage.Run.lastMovement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.SumPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.SumPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.SumPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Base.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Current.base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Accumulation.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Accumulation.Run.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail.Packet.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Setup.afterCount,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Setup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Setup.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.Access.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount.saved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Run.returned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Enter.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.Front.packetStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.AddAt.packet,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront.SumRun.packet,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Access.front,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Front.registers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Front.flipStack,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront.Front.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPoints.Run.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup.held,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.copiedPC,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketBuild.Run.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.Grants.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad.Start.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.Setup.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketTwist.Setup.frameState,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.TranscriptPlan.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.DecisionPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.DecisionPlan.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.DecisionPlan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Decision.AccessPlan.support,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Decision.Run.published,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Setup.stackAtCall,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Run.published,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.Grants.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing.AccessPlan.setup,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToSeed.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToReturn.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Plan.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Complete.observed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.Stopped.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation.ToReturn.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.callDecode,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.installedDecode,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.wrapper,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Memory.rights,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.screen,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Flow.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Flow.wrapper,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Flow.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.parse,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.validate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Visit.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Flow.visit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.patched,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.launchMemory,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.swapMemory,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.pointStart,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.land,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Landing.moved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Landing.close,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Landing.source,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Landing.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.Resumed.negation,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Site.placement,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Run.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Run.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash.Site.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.hash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.ofEval,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.decode,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Visit.follow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.parseVisit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.digestVisit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.validationPair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.rowPair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Segment.record,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.verified,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs.Serial.walk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.negateScalar,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.canonicalScalar,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.prepareDifference,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.copyBlock,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.copyGenerator,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.differenceBody,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.differenceJump,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.differences,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.accumulate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.combination,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.weighting,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.CombinationSchedule.stable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.CombinationSchedule.execute,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.mulPoint,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.addPoint,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.randomHash,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.randomReduce,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.Run.serial,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.Run.stable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.randomRound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash.reduced,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.encoding,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.transfer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.record,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.transcript,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.jumpWeight,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.multiply,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.weights,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.seed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.finishBatch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.pairing,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.decision,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.proceed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.executions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.flipImage,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.flipWalk,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.flipRun,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.flipEntry,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.seeded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.executed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.packetCopy,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.packetTwist,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.packetPoints,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.packet,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.publish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Binding.installed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Binding.sharedSHA,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.exactReturn,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Call.code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Call.realize,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Call.paired,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.platform,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.kzg_verify_blob_kzg_proof_batch.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
