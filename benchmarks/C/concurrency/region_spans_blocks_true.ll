; ModuleID = 'region_spans_blocks_true.c'
source_filename = "region_spans_blocks_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @inc2(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  %3 = alloca i32, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
    #dbg_declare(ptr %3, !22, !DIExpression(), !23)
  store i32 0, ptr %3, align 4, !dbg !23
  call void @__VERIFIER_atomic_begin(), !dbg !24
  br label %4, !dbg !25

4:                                                ; preds = %7, %1
  %5 = load i32, ptr %3, align 4, !dbg !26
  %6 = icmp slt i32 %5, 2, !dbg !27
  br i1 %6, label %7, label %12, !dbg !25

7:                                                ; preds = %4
  %8 = load i32, ptr @x, align 4, !dbg !28
  %9 = add nsw i32 %8, 1, !dbg !30
  store i32 %9, ptr @x, align 4, !dbg !31
  %10 = load i32, ptr %3, align 4, !dbg !32
  %11 = add nsw i32 %10, 1, !dbg !33
  store i32 %11, ptr %3, align 4, !dbg !34
  br label %4, !dbg !25, !llvm.loop !35

12:                                               ; preds = %4
  call void @__VERIFIER_atomic_end(), !dbg !37
  ret ptr null, !dbg !38
}

declare void @__VERIFIER_atomic_begin() #1

declare void @__VERIFIER_atomic_end() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !39 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !42, !DIExpression(), !46)
    #dbg_declare(ptr %3, !47, !DIExpression(), !48)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @inc2, ptr noundef null) #3, !dbg !49
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @inc2, ptr noundef null) #3, !dbg !50
  %6 = load i32, ptr %2, align 4, !dbg !51
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !52
  %8 = load i32, ptr %3, align 4, !dbg !53
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !54
  %10 = load i32, ptr @x, align 4, !dbg !55
  %11 = icmp ne i32 %10, 4, !dbg !57
  br i1 %11, label %12, label %13, !dbg !58

12:                                               ; preds = %0
  call void @reach_error(), !dbg !59
  br label %13, !dbg !59

13:                                               ; preds = %12, %0
  ret i32 0, !dbg !60
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 8, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (6ubuntu3)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "region_spans_blocks_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "e55076157daa3febe5bdcb208f774559")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.7 (6ubuntu3)"}
!15 = distinct !DISubprogram(name: "inc2", scope: !3, file: !3, line: 9, type: !16, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 9, type: !18)
!21 = !DILocation(line: 9, column: 18, scope: !15)
!22 = !DILocalVariable(name: "i", scope: !15, file: !3, line: 10, type: !5)
!23 = !DILocation(line: 10, column: 7, scope: !15)
!24 = !DILocation(line: 11, column: 3, scope: !15)
!25 = !DILocation(line: 12, column: 3, scope: !15)
!26 = !DILocation(line: 12, column: 10, scope: !15)
!27 = !DILocation(line: 12, column: 12, scope: !15)
!28 = !DILocation(line: 13, column: 9, scope: !29)
!29 = distinct !DILexicalBlock(scope: !15, file: !3, line: 12, column: 17)
!30 = !DILocation(line: 13, column: 11, scope: !29)
!31 = !DILocation(line: 13, column: 7, scope: !29)
!32 = !DILocation(line: 14, column: 9, scope: !29)
!33 = !DILocation(line: 14, column: 11, scope: !29)
!34 = !DILocation(line: 14, column: 7, scope: !29)
!35 = distinct !{!35, !25, !36}
!36 = !DILocation(line: 15, column: 3, scope: !15)
!37 = !DILocation(line: 16, column: 3, scope: !15)
!38 = !DILocation(line: 17, column: 3, scope: !15)
!39 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 19, type: !40, scopeLine: 19, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!40 = !DISubroutineType(types: !41)
!41 = !{!5}
!42 = !DILocalVariable(name: "t1", scope: !39, file: !3, line: 20, type: !43)
!43 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !44, line: 27, baseType: !45)
!44 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8e06fe5d0f3f3d4ee6a7a8929dd2b809")
!45 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!46 = !DILocation(line: 20, column: 13, scope: !39)
!47 = !DILocalVariable(name: "t2", scope: !39, file: !3, line: 20, type: !43)
!48 = !DILocation(line: 20, column: 17, scope: !39)
!49 = !DILocation(line: 21, column: 3, scope: !39)
!50 = !DILocation(line: 22, column: 3, scope: !39)
!51 = !DILocation(line: 23, column: 16, scope: !39)
!52 = !DILocation(line: 23, column: 3, scope: !39)
!53 = !DILocation(line: 24, column: 16, scope: !39)
!54 = !DILocation(line: 24, column: 3, scope: !39)
!55 = !DILocation(line: 25, column: 7, scope: !56)
!56 = distinct !DILexicalBlock(scope: !39, file: !3, line: 25, column: 7)
!57 = !DILocation(line: 25, column: 9, scope: !56)
!58 = !DILocation(line: 25, column: 7, scope: !39)
!59 = !DILocation(line: 25, column: 15, scope: !56)
!60 = !DILocation(line: 26, column: 3, scope: !39)
